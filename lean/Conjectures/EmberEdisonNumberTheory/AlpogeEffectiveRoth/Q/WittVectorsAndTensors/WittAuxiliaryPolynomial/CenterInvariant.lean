module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.Q.WittVectorsAndTensors.FilteredWittVectors.MulCompatibleAddSubgroups

@[expose] public section

noncomputable section
namespace WittVectorDegrees
open MvPolynomial
open scoped Polynomial ENNReal

namespace SiegelImpl

lemma sumEqPow_6 (x : ℝ≥0∞) (d : ℕ) :
    ∑' s : ℕ, (if d ≤ s then x ^ s else 0) = x ^ d * (1 - x)⁻¹ := by
  have hg : Function.Injective (fun t : ℕ => t + d) := add_left_injective d
  rw [← hg.tsum_eq]
  · simp only [le_add_iff_nonneg_left, zero_le, if_true, pow_add]
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_geometric, mul_comm]
  · intro s hs
    simp only [Function.mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hs
    exact ⟨s - d, Nat.sub_add_cancel hs.1⟩

open Classical in
lemma centerInvariant {A : Type*} (σ : A → ℕ) (x : ℝ≥0∞) :
    ∑' s : ℕ, x ^ s * ∑' a, (if σ a ≤ s then (1:ℝ≥0∞) else 0) = (1 - x)⁻¹ * ∑' a, x ^ σ a := by
  simp_rw [← ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_comm]
  congr 1; ext a
  rw [mul_comm ((1 - x)⁻¹), ← sumEqPow_6 x (σ a)]
  congr 1; ext s; split_ifs <;> simp

end SiegelImpl

theorem actionEqY {A C k : Type*} [Field k] (σ : A → ℕ) (subMembership : C → ℕ) {x : ℝ≥0∞} (hx0 : 0 < x)
    (hx : x < 1) (h : ∑' c, x ^ subMembership c < ∑' a, x ^ σ a) (M : C → A → k)
    (hM : ∀ c a, M c a ≠ 0 → subMembership c ≤ σ a) :
    ∃ u : A →₀ k, u ≠ 0 ∧ ∀ c, (u.sum fun a t => t * M c a) = 0 := by
  classical
  set MulIdentityElimBoundCondition : ℕ → ℝ≥0∞ := fun s => ∑' a, if σ a ≤ s then (1:ℝ≥0∞) else 0 with hNoetherian
  set setoidSmul : ℕ → ℝ≥0∞ := fun s => ∑' c, if subMembership c ≤ s then (1:ℝ≥0∞) else 0 with hNCImpl
  have h1x : (1 - x)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.2 (ENNReal.sub_ne_top ENNReal.one_ne_top)
  have hSubNeENNReal : (1 - x)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (tsub_pos_of_lt hx).ne'
  have hlt : ∑' s, x ^ s * setoidSmul s < ∑' s, x ^ s * MulIdentityElimBoundCondition s := by
    simp only [hNoetherian, hNCImpl]
    rw [SiegelImpl.centerInvariant, SiegelImpl.centerInvariant]; exact ENNReal.mul_lt_mul_right h1x hSubNeENNReal h
  obtain ⟨s, hs⟩ : ∃ s, setoidSmul s < MulIdentityElimBoundCondition s := by
    by_contra hNeInProof; push Not at hNeInProof
    exact hlt.not_ge (ENNReal.tsum_le_tsum fun s => mul_le_mul_right (hNeInProof s) _)
  have hfin : {c | (1:ℝ≥0∞) ≤ if subMembership c ≤ s then 1 else 0}.Finite :=
    ENNReal.finite_const_le_of_tsum_ne_top (hs.trans_le le_top).ne one_ne_zero
  set CsImpl := hfin.toFinset with toFinsetErase
  have hCs : ∀ c, c ∈ CsImpl ↔ subMembership c ≤ s := by
    intro c; simp only [toFinsetErase, Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    split_ifs with hc <;> simp [hc]
  have hSetoidSmulEqCard : setoidSmul s = CsImpl.card := by
    simp only [hNCImpl]
    rw [tsum_eq_sum (s := CsImpl)]
    · rw [Finset.sum_congr rfl (fun c hc => if_pos ((hCs c).1 hc))]; simp
    · intro c hc; rw [if_neg (fun h' => hc ((hCs c).2 h'))]
  rw [hSetoidSmulEqCard] at hs
  simp only [hNoetherian] at hs
  rw [ENNReal.tsum_eq_iSup_sum, lt_iSup_iff] at hs
  obtain ⟨t, ht⟩ := hs
  rw [Finset.sum_boole] at ht
  set t' := t.filter (fun a => σ a ≤ s) with ht'
  have hcard : CsImpl.card < t'.card := by exact_mod_cast ht
  let ψ : (t' → k) →ₗ[k] (CsImpl → k) :=
    { toFun := fun v c => ∑ a : t', v a * M c a
      map_add' := by intro v w; ext c; simp [add_mul, Finset.sum_add_distrib]
      map_smul' := by intro r v; ext c; simp [Finset.mul_sum, mul_assoc] }
  have hkerImpl := LinearMap.ker_ne_bot_of_finrank_lt (f := ψ) (by simpa using hcard)
  obtain ⟨v, hvImpl, hv0Impl⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hkerImpl
  refine ⟨Finsupp.embDomain (Function.Embedding.subtype (· ∈ t'))
    (Finsupp.equivFunOnFinite.symm v), ?_, ?_⟩
  · rw [Ne, Finsupp.embDomain_eq_zero]
    intro h0; apply hv0Impl
    have := congrArg Finsupp.equivFunOnFinite h0
    rw [Equiv.apply_symm_apply] at this
    rw [this]; ext; simp
  · intro c
    rw [Finsupp.sum_embDomain, Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, Function.Embedding.subtype_apply]
    by_cases hc : c ∈ CsImpl
    · have := congrFun (LinearMap.mem_ker.1 hvImpl) ⟨c, hc⟩
      simpa [ψ] using this
    · refine Finset.sum_eq_zero fun a _ => ?_
      have ha : σ a.1 ≤ s := (Finset.mem_filter.1 a.2).2
      have : M c a.1 = 0 := by
        by_contra hNeInProof
        exact hc ((hCs c).2 ((hM c a.1 hNeInProof).trans ha))
      simp [this]

end WittVectorDegrees
