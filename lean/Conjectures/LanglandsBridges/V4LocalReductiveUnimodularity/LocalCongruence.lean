import Mathlib
import Conjectures.LanglandsBridges.V4LocalReductiveUnimodularity.Unimodular
import Conjectures.LanglandsBridges.V4LocalReductiveUnimodularity.DvrIndex
import Conjectures.LanglandsBridges.V4LocalReductiveUnimodularity.AdDet
import Conjectures.LanglandsBridges.V4LocalReductiveUnimodularity.LocalAlgebra
import Conjectures.LanglandsBridges.V4LocalReductiveUnimodularity.LocalAlgebra2
import Conjectures.LanglandsBridges.V4LocalReductiveUnimodularity.LocalVanish
import Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.CenterOfHv5
import Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.CenterOfHv2
import Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.OrdComplete
import Conjectures.LanglandsBridges.V4InnerCenterCompactDegreeLattice.CenterPart4

/-!
Local congruence subgroup index equality and existence of a bi-invariant Haar measure
on the adelic group `A = ∏'_v (H v, K v)`, valid in all characteristics (including `p = 2, 3`).
-/

namespace V4LRU.LocalCongruence
noncomputable section

open MvPolynomial Filter Topology MeasureTheory
open scoped BigOperators Classical RestrictedProduct

/-- Helper: valuation of a finite sum bounded by `B` (for any valuation). -/
private lemma val_sum_le {R Γ α : Type*} [Ring R] [LinearOrderedCommGroupWithZero Γ]
    (v : Valuation R Γ) (S : Finset α) (f : α → R) (B : Γ)
    (hf : ∀ x ∈ S, v (f x) ≤ B) : v (∑ x ∈ S, f x) ≤ B := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert x S hx ih =>
    rw [Finset.sum_insert hx]
    exact (v.map_add _ _).trans (max_le (hf x (Finset.mem_insert_self x S))
      (ih fun y hy => hf y (Finset.mem_insert_of_mem hy)))

/-- Uniqueness of the Newton-Hensel root in a sufficiently small ball around `0`. -/
lemma unique_root_small {K : Type*} [Field K] [Valued K (WithZero (Multiplicative ℤ))]
    {r' s : ℕ}
    (fK : Fin s → MvPolynomial (Fin r' ⊕ Fin s) K)
    (J0K : Matrix (Fin s) (Fin s) K)
    (hJ0K_def : ∀ b a, J0K b a = eval 0 (pderiv (Sum.inr a) (fK b)))
    (hJ0K : IsUnit J0K.det) :
    ∃ M_uniq : ℕ, ∀ (u : Fin r' → K) (v₁ v₂ : Fin s → K),
      (∀ i, Valued.v (u i) ≤ WithZero.exp (-(M_uniq : ℤ))) →
      (∀ a, Valued.v (v₁ a) ≤ WithZero.exp (-(M_uniq : ℤ))) →
      (∀ a, Valued.v (v₂ a) ≤ WithZero.exp (-(M_uniq : ℤ))) →
      (∀ b, eval (Sum.elim u v₁) (fK b) = 0) →
      (∀ b, eval (Sum.elim u v₂) (fK b) = 0) →
      v₁ = v₂ := by
  -- Bound coefficients of fK and J0K⁻¹
  have hex_k : ∀ x : K, ∃ m : ℕ, Valued.v x ≤ WithZero.exp (m : ℤ) := fun x => by
    cases hv : Valued.v x with
    | zero => exact ⟨0, by simp⟩
    | coe g => exact ⟨(Multiplicative.toAdd g).toNat, by
        change WithZero.exp (Multiplicative.toAdd g) ≤ WithZero.exp ((Multiplicative.toAdd g).toNat : ℤ)
        exact WithZero.exp_le_exp.mpr (Int.self_le_toNat _)⟩
  choose fnF hfnF using fun p : Fin s × ((Fin r' ⊕ Fin s) →₀ ℕ) => hex_k ((fK p.1).coeff p.2)
  let Ssup := (Finset.univ : Finset (Fin s)).biUnion fun b => (fK b).support.image fun α => (b, α)
  let Cf : ℕ := Ssup.sup fnF
  have hCf : ∀ b α, α ∈ (fK b).support → Valued.v ((fK b).coeff α) ≤ WithZero.exp (Cf : ℤ) :=
    fun b α hα => (hfnF (b, α)).trans (WithZero.exp_le_exp.mpr (by
      exact_mod_cast Finset.le_sup (f := fnF)
        (Finset.mem_biUnion.mpr ⟨b, Finset.mem_univ b, Finset.mem_image_of_mem _ hα⟩)))
  choose fnJ hfnJ using fun p : Fin s × Fin s => hex_k (J0K⁻¹ p.1 p.2)
  let CJ : ℕ := Finset.univ.sup fnJ
  have hCJ : ∀ a b, Valued.v (J0K⁻¹ a b) ≤ WithZero.exp (CJ : ℤ) := fun a b =>
    (hfnJ (a, b)).trans (WithZero.exp_le_exp.mpr (by
      exact_mod_cast Finset.le_sup (f := fnJ) (Finset.mem_univ (a, b))))
  refine ⟨Cf + CJ + 1, fun u v₁ v₂ hu hv₁ hv₂ h1 h2 => ?_⟩
  let M : ℕ := Cf + CJ + 1
  by_cases hs : s = 0
  · funext a; exact absurd a.isLt (by omega)
  haveI : Nonempty (Fin s) := ⟨⟨0, Nat.pos_of_ne_zero hs⟩⟩
  obtain ⟨a₀, _, ha₀_max⟩ := Finset.exists_max_image Finset.univ (fun a => Valued.v (v₁ a - v₂ a))
    Finset.univ_nonempty
  set Δ := Valued.v (v₁ a₀ - v₂ a₀)
  by_contra hne
  have hΔ_pos : 0 < Δ := by
    obtain ⟨a, ha⟩ := Function.ne_iff.mp hne
    have hpos : 0 < Valued.v (v₁ a - v₂ a) :=
      zero_lt_iff.mpr (by rw [ne_eq, Valuation.zero_iff]; exact sub_ne_zero.mpr ha)
    exact hpos.trans_le (ha₀_max a (Finset.mem_univ a))
  -- For each b, fK b (u, v₁) - fK b (u, v₂) - ∑ a, J0K b a * (v₁ a - v₂ a) has val ≤ exp (Cf - M) * Δ
  have hrem_bd : ∀ b : Fin s,
      Valued.v (∑ a : Fin s, J0K b a * (v₁ a - v₂ a)) ≤ WithZero.exp ((Cf : ℤ) - M) * Δ := by
    intro b
    have hdiff0 : eval (Sum.elim u v₁) (fK b) - eval (Sum.elim u v₂) (fK b) = 0 := by
      rw [h1 b, h2 b, sub_self]
    have hrewrite : ∑ a : Fin s, J0K b a * (v₁ a - v₂ a) =
        -(∑ α ∈ (fK b).support.filter (fun α => 2 ≤ α.sum (fun _ e => e)),
          (fK b).coeff α * (∏ j, Sum.elim u v₁ j ^ α j - ∏ j, Sum.elim u v₂ j ^ α j)) := by
      have hsub : eval (Sum.elim u v₁) (fK b) - eval (Sum.elim u v₂) (fK b) =
          ∑ α ∈ (fK b).support, (fK b).coeff α *
            (∏ j, Sum.elim u v₁ j ^ α j - ∏ j, Sum.elim u v₂ j ^ α j) := by
        rw [eval_eq', eval_eq', ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun α _ => by rw [← mul_sub]
      have hsplit : (fK b).support =
          (fK b).support.filter (fun α => α.sum (fun _ e => e) < 2) ∪
          (fK b).support.filter (fun α => 2 ≤ α.sum (fun _ e => e)) := by
        ext α; simp only [Finset.mem_union, Finset.mem_filter]
        exact ⟨fun h => if hd : α.sum (fun _ e => e) < 2 then Or.inl ⟨h, hd⟩ else Or.inr ⟨h, by omega⟩,
               fun h => h.elim And.left And.left⟩
      rw [hsub, hsplit, Finset.sum_union (Finset.disjoint_filter.mpr fun _ _ h1 h2 => by omega)] at hdiff0
      have hlin_eq : ∑ α ∈ (fK b).support.filter (fun α => α.sum (fun _ e => e) < 2),
          (fK b).coeff α * (∏ j, Sum.elim u v₁ j ^ α j - ∏ j, Sum.elim u v₂ j ^ α j) =
          ∑ a : Fin s, J0K b a * (v₁ a - v₂ a) := by
        have hterm : ∀ α ∈ (fK b).support.filter (fun α => α.sum (fun _ e => e) < 2),
            (fK b).coeff α * (∏ j, Sum.elim u v₁ j ^ α j - ∏ j, Sum.elim u v₂ j ^ α j) =
            ∑ a : Fin s, if α = Finsupp.single (Sum.inr a) 1 then J0K b a * (v₁ a - v₂ a) else 0 := by
          intro α hα
          have hlt : ∑ l ∈ α.support, α l < 2 := (Finset.mem_filter.mp hα).2
          by_cases h0 : α = 0
          · subst h0; simp [Finsupp.single_ne_zero.mpr one_ne_zero |>.symm]
          · obtain ⟨j, hj⟩ := Finsupp.ne_iff.mp h0
            simp only [Finsupp.coe_zero, Pi.zero_apply] at hj
            have hsing : α = Finsupp.single j 1 := by
              ext k; by_cases hkj : k = j
              · subst hkj; simp
                have := Finset.single_le_sum (f := fun l => α l) (fun _ _ => Nat.zero_le _)
                  (Finsupp.mem_support_iff.mpr hj)
                omega
              · simp only [Finsupp.single_eq_of_ne hkj]; by_contra hkn
                have hsub' : ({j, k} : Finset (Fin r' ⊕ Fin s)) ⊆ α.support := fun l hl => by
                  rcases Finset.mem_insert.mp hl with rfl | hl
                  · exact Finsupp.mem_support_iff.mpr hj
                  · rw [Finset.mem_singleton.mp hl]; exact Finsupp.mem_support_iff.mpr hkn
                have := Finset.sum_le_sum_of_subset (f := fun l => α l) hsub'
                rw [Finset.sum_pair (Ne.symm hkj)] at this
                have := Finset.single_le_sum (f := fun l => α l) (fun _ _ => Nat.zero_le _)
                  (Finsupp.mem_support_iff.mpr hj)
                have := Finset.single_le_sum (f := fun l => α l) (fun _ _ => Nat.zero_le _)
                  (Finsupp.mem_support_iff.mpr hkn)
                omega
            subst hsing
            cases j with
            | inl i =>
              have heq_p : ∀ v : Fin s → K, ∏ k, Sum.elim u v k ^ Finsupp.single (Sum.inl i) 1 k = u i :=
                fun v => by
                  rw [Finset.prod_eq_single (Sum.inl i)]
                  · simp
                  · intro k _ hk; simp [Finsupp.single_eq_of_ne hk]
                  · intro h; exact absurd (Finset.mem_univ _) h
              rw [heq_p v₁, heq_p v₂, sub_self, mul_zero]
              exact (Finset.sum_eq_zero fun a _ => if_neg fun h =>
                by cases (Finsupp.single_left_inj one_ne_zero).mp h).symm
            | inr a =>
              have heq_p : ∀ v : Fin s → K, ∏ k, Sum.elim u v k ^ Finsupp.single (Sum.inr a) 1 k = v a :=
                fun v => by
                  rw [Finset.prod_eq_single (Sum.inr a)]
                  · simp
                  · intro k _ hk; simp [Finsupp.single_eq_of_ne hk]
                  · intro h; exact absurd (Finset.mem_univ _) h
              rw [heq_p v₁, heq_p v₂, Finset.sum_eq_single a]
              · rw [if_pos rfl, hJ0K_def b a, eval_zero, constantCoeff_eq, coeff_pderiv]; simp
              · intro a' _ hne'; exact if_neg fun h =>
                  hne' (Sum.inr.inj ((Finsupp.single_left_inj one_ne_zero).mp h.symm))
              · intro h; exact absurd (Finset.mem_univ a) h
        calc _ = ∑ α ∈ (fK b).support.filter (fun α => α.sum (fun _ e => e) < 2),
                ∑ a : Fin s, if α = Finsupp.single (Sum.inr a) 1 then J0K b a * (v₁ a - v₂ a) else 0 :=
              Finset.sum_congr rfl hterm
          _ = ∑ a : Fin s, ∑ α ∈ (fK b).support.filter (fun α => α.sum (fun _ e => e) < 2),
                if α = Finsupp.single (Sum.inr a) 1 then J0K b a * (v₁ a - v₂ a) else 0 :=
              Finset.sum_comm
          _ = ∑ a : Fin s, J0K b a * (v₁ a - v₂ a) := Finset.sum_congr rfl fun a _ => by
              by_cases hmem : Finsupp.single (Sum.inr a) 1 ∈ (fK b).support
              · rw [Finset.sum_eq_single (Finsupp.single (Sum.inr a) 1)]
                · simp
                · intro α _ hne'; simp [hne']
                · intro h; exact absurd (Finset.mem_filter.mpr ⟨hmem, by simp [Finsupp.sum_single_index]⟩) h
              · have hc0 : J0K b a = 0 := by
                  rw [hJ0K_def b a, eval_zero, constantCoeff_eq, coeff_pderiv]; simp [notMem_support_iff.mp hmem]
                rw [hc0, zero_mul]
                exact Finset.sum_eq_zero fun α hα => if_neg fun (h : α = Finsupp.single (Sum.inr a) 1) =>
                  hmem (h ▸ (Finset.mem_filter.mp hα).1)
      rw [hlin_eq] at hdiff0
      exact eq_neg_of_add_eq_zero_left hdiff0
    rw [hrewrite, Valued.v.map_neg]
    refine val_sum_le Valued.v _ _ _ fun α hα => ?_
    obtain ⟨hαs, hα2⟩ := Finset.mem_filter.mp hα
    rw [map_mul]
    have hpt1 : ∀ j, Valued.v (Sum.elim u v₁ j) ≤ WithZero.exp (-(M : ℤ)) := fun j => by
      cases j with | inl i => exact hu i | inr a => exact hv₁ a
    have hpt2 : ∀ j, Valued.v (Sum.elim u v₂ j) ≤ WithZero.exp (-(M : ℤ)) := fun j => by
      cases j with | inl i => exact hu i | inr a => exact hv₂ a
    have hpt_d : ∀ j, Valued.v (Sum.elim u v₁ j - Sum.elim u v₂ j) ≤ Δ := fun j => by
      cases j with
      | inl i => simp
      | inr a => exact ha₀_max a (Finset.mem_univ a)
    have hmon : ∀ (l : List (Fin r' ⊕ Fin s)), 1 ≤ l.length →
        Valued.v ((l.map (Sum.elim u v₁)).prod - (l.map (Sum.elim u v₂)).prod) ≤
          WithZero.exp (-(((l.length - 1 : ℕ) : ℤ) * M)) * Δ := fun l => by
      induction l with
      | nil => intro h; simp at h
      | cons j l ih =>
        intro _
        cases l with
        | nil => simpa using hpt_d j
        | cons k l' =>
          have hlen : (j :: k :: l').length - 1 = (k :: l').length := rfl
          rw [hlen]
          set p1 := ((k :: l').map (Sum.elim u v₁)).prod
          set p2 := ((k :: l').map (Sum.elim u v₂)).prod
          have hm1 : ((j :: k :: l').map (Sum.elim u v₁)).prod = Sum.elim u v₁ j * p1 := rfl
          have hm2 : ((j :: k :: l').map (Sum.elim u v₂)).prod = Sum.elim u v₂ j * p2 := rfl
          rw [hm1, hm2, show Sum.elim u v₁ j * p1 - Sum.elim u v₂ j * p2 =
              (Sum.elim u v₁ j - Sum.elim u v₂ j) * p1 + Sum.elim u v₂ j * (p1 - p2) by ring]
          have hpl : ∀ t : List (Fin r' ⊕ Fin s),
              Valued.v ((t.map (Sum.elim u v₁)).prod) ≤ WithZero.exp (-((t.length : ℤ) * M)) := fun t => by
            induction t with
            | nil => simp
            | cons x t iht =>
              simp only [List.map_cons, List.prod_cons, List.length_cons, map_mul]
              exact (mul_le_mul' (hpt1 x) iht).trans_eq (by
                rw [← WithZero.exp_add]; congr 1; push_cast; ring)
          refine (Valued.v.map_add _ _).trans (max_le ?_ ?_)
          · rw [map_mul, mul_comm]
            exact mul_le_mul' (hpl (k :: l')) (hpt_d j)
          · rw [map_mul]
            have hih := ih (by simp)
            calc Valued.v (Sum.elim u v₂ j) *
                  Valued.v (((k :: l').map (Sum.elim u v₁)).prod - ((k :: l').map (Sum.elim u v₂)).prod)
                ≤ WithZero.exp (-(M : ℤ)) *
                  (WithZero.exp (-((((k :: l').length - 1 : ℕ) : ℤ) * M)) * Δ) :=
                  mul_le_mul' (hpt2 j) hih
              _ = WithZero.exp (-(((k :: l').length : ℤ) * M)) * Δ := by
                  rw [← mul_assoc, ← WithZero.exp_add]; congr 1; congr 1
                  simp only [List.length_cons, Nat.add_sub_cancel]; push_cast; ring
    let l : List (Fin r' ⊕ Fin s) := α.support.toList.flatMap fun j => List.replicate (α j) j
    have hprod_eq : ∀ fn : Fin r' ⊕ Fin s → K, ∏ j, fn j ^ α j = (l.map fn).prod := fun fn => by
      rw [← Finset.prod_subset (Finset.subset_univ α.support) fun j _ hj => by
        rw [Finsupp.notMem_support_iff.mp hj, pow_zero]]
      have hfm : ∀ (t : List (Fin r' ⊕ Fin s)),
          ((t.flatMap fun j => List.replicate (α j) j).map fn).prod = (t.map fun j => fn j ^ α j).prod := fun t => by
        induction t with
        | nil => simp
        | cons x t iht => simp [List.flatMap_cons, List.map_append, List.prod_append, List.map_replicate, List.prod_replicate, iht]
      rw [hfm]
      rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    have hlen : l.length = α.sum (fun _ e => e) := by
      dsimp [l]; rw [List.length_flatMap]
      simp_rw [List.length_replicate]
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    rw [hprod_eq (Sum.elim u v₁), hprod_eq (Sum.elim u v₂)]
    calc Valued.v ((fK b).coeff α) *
          Valued.v ((l.map (Sum.elim u v₁)).prod - (l.map (Sum.elim u v₂)).prod)
        ≤ WithZero.exp (Cf : ℤ) * (WithZero.exp (-(((l.length - 1 : ℕ) : ℤ) * M)) * Δ) :=
          mul_le_mul' (hCf b α hαs) (hmon l (by omega))
      _ = WithZero.exp ((Cf : ℤ) + -(((l.length - 1 : ℕ) : ℤ) * M)) * Δ := by
          rw [← mul_assoc, ← WithZero.exp_add]
      _ ≤ WithZero.exp ((Cf : ℤ) - M) * Δ := mul_le_mul' (WithZero.exp_le_exp.mpr (by
          have h1 : (1 : ℤ) ≤ ((l.length - 1 : ℕ) : ℤ) := by omega
          nlinarith)) le_rfl
  -- Recover v₁ a₀ - v₂ a₀ via J0K⁻¹ and get strict contraction Δ ≤ exp (-1) * Δ!
  have hrec : v₁ a₀ - v₂ a₀ = ∑ b : Fin s, J0K⁻¹ a₀ b * ∑ a : Fin s, J0K b a * (v₁ a - v₂ a) := by
    calc v₁ a₀ - v₂ a₀ = (1 : Matrix (Fin s) (Fin s) K).mulVec (v₁ - v₂) a₀ := by simp
      _ = (J0K⁻¹ * J0K).mulVec (v₁ - v₂) a₀ := by rw [Matrix.nonsing_inv_mul J0K hJ0K]
      _ = J0K⁻¹.mulVec (J0K.mulVec (v₁ - v₂)) a₀ := by rw [Matrix.mulVec_mulVec]
      _ = ∑ b : Fin s, J0K⁻¹ a₀ b * ∑ a : Fin s, J0K b a * (v₁ a - v₂ a) := by
          simp [Matrix.mulVec, dotProduct]
  have hcontr : Δ ≤ WithZero.exp (-1 : ℤ) * Δ := by
    change Valued.v (v₁ a₀ - v₂ a₀) ≤ _
    rw [hrec]
    refine val_sum_le Valued.v _ _ _ fun b _ => ?_
    rw [map_mul]
    calc Valued.v (J0K⁻¹ a₀ b) * Valued.v (∑ a, J0K b a * (v₁ a - v₂ a))
        ≤ WithZero.exp (CJ : ℤ) * (WithZero.exp ((Cf : ℤ) - M) * Δ) :=
          mul_le_mul' (hCJ a₀ b) (hrem_bd b)
      _ = WithZero.exp ((CJ : ℤ) + ((Cf : ℤ) - M)) * Δ := by rw [← mul_assoc, ← WithZero.exp_add]
      _ = WithZero.exp (-1 : ℤ) * Δ := by congr 2; dsimp [M]; omega
  have hlt : WithZero.exp (-1 : ℤ) * Δ < Δ := by
    calc WithZero.exp (-1 : ℤ) * Δ < 1 * Δ :=
          mul_lt_mul_of_pos_right (by
            rw [show (1 : WithZero (Multiplicative ℤ)) = WithZero.exp 0 from rfl, WithZero.exp_lt_exp]
            omega) hΔ_pos
      _ = Δ := one_mul Δ
  exact hlt.not_ge hcontr

end
end V4LRU.LocalCongruence
