import Conjectures.EdgePublic.TothDistantOrbitDurationBridge.TightTail

open MeasureTheory TothFarBridge
open scoped NNReal ENNReal Real

namespace DistantBridge.RW
noncomputable section

variable {d : ℕ} {Ξ : Type} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
  {N : Dir d → ℝ → Ξ → ℕ}

def high (N : Dir d → ℝ → Ξ → ℕ) (a z : ℝ) (j : Dir d) (U : Finset ℝ) : Set Ξ :=
  {ξ | ∃ u ∈ U, z < signed N a u ξ j}

lemma high_meas (hN : ∀ i t, Measurable (N i t)) (a z : ℝ) (j : Dir d) (U : Finset ℝ) :
    MeasurableSet (high N a z j U) := by
  have he : high N a z j U = ⋃ u ∈ U, {ξ | z < signed N a u ξ j} := by
    ext ξ
    simp [high]
  rw [he]
  exact MeasurableSet.biUnion U.countable_toSet
    (fun u _ => measurableSet_lt measurable_const (signed_meas hN a u j))

omit [MeasurableSpace Ξ] in
lemma same_signed (hm : ∀ i ξ, Monotone (fun t => N i t ξ))
    {a r u : ℝ} (ha : a ≤ r) (hu : a ≤ u) {ξ ζ : Ξ}
    (hr : tab N a r ξ = tab N a r ζ) (he : tab N a u ξ = tab N a u ζ) (j : Dir d) :
    signed N r u ξ j = signed N r u ζ j := by
  have e (b : ℝ) (hb : a ≤ b) (h : tab N a b ξ = tab N a b ζ) :
      signed N a b ξ j = signed N a b ζ j := by
    unfold signed
    rw [delta_tab hm hb,delta_tab hm hb,h]
  exact add_left_cancel ((e r ha hr).symm ▸
    (show signed N a r ξ j + signed N r u ξ j = signed N a r ζ j + signed N r u ζ j by
      rw [← signed_add, ← signed_add, e u hu he]))

lemma finite_max (hN : ∀ i t, Measurable (N i t)) (hm : ∀ i ξ, Monotone (fun t => N i t ξ))
    (hL : JointLaw ν N) {a b z : ℝ} (ha : 0 ≤ a) (hab : 1 ≤ b-a) (hz : 0 < z)
    (j : Dir d) (U : Finset ℝ) (hu : ∀ u ∈ U, a ≤ u ∧ u ≤ b) :
    ν.real (high N a z j U) ≤ 768 * Real.exp 1 * (b-a)^2 / z^4 := by
  classical
  let E := fun t => {ξ | z < signed N a t ξ j}
  let V := fun t => U.filter (fun v => v < t)
  let A := fun t => E t \ high N a z j (V t)
  let B := fun t => {ξ | 0 ≤ signed N t b ξ j}
  let C := fun t => A t ∩ B t
  have first : high N a z j U ⊆ ⋃ t ∈ U, A t := by
    rintro ξ ⟨u,hu',he⟩
    let W := U.filter (fun t => z < signed N a t ξ j)
    have hw : W.Nonempty := ⟨u,Finset.mem_filter.mpr ⟨hu',he⟩⟩
    let t := W.min' hw
    obtain ⟨ht,hte⟩ := Finset.mem_filter.mp (show t ∈ W from W.min'_mem hw)
    refine Set.mem_iUnion₂.mpr ⟨t,ht,hte,?_⟩
    rintro ⟨v,hv,hve⟩
    obtain ⟨hvU,hvt⟩ := Finset.mem_filter.mp hv
    exact hvt.not_ge (Finset.min'_le W _ (Finset.mem_filter.mpr ⟨hvU,hve⟩))
  have hdis : Set.PairwiseDisjoint (↑U) C := by
    intro t ht u hu' hne
    refine Set.disjoint_left.mpr fun ξ hξ hξ' => ?_
    rcases hne.lt_or_gt with h|h
    · exact hξ'.1.2 ⟨t, Finset.mem_filter.mpr ⟨ht,h⟩, hξ.1.1⟩
    · exact hξ.1.2 ⟨u, Finset.mem_filter.mpr ⟨hu',h⟩, hξ'.1.1⟩
  have hmeas : ∀ t ∈ U, MeasurableSet (C t) := fun t _ =>
    ((measurableSet_lt measurable_const (signed_meas hN a t j)).diff
      (high_meas hN _ _ _ _)).inter (measurableSet_le measurable_const (signed_meas hN t b j))
  have factor2 (t : ℝ) (ht : t ∈ U) : ν.real (A t) ≤ 2 * ν.real (C t) := by
    have h1 := (hu t ht).1
    have h2 := (hu t ht).2
    have hfactor : ν.real (C t) = ν.real (A t) * ν.real (B t) := by
      rcases h2.eq_or_lt with rfl|hlt
      · have he : B t = Set.univ := by ext; simp [B,signed,delta]
        simp [C,he]
      let S := insert t (V t)
      have hs : ∀ s ∈ S, a ≤ s ∧ s ≤ t := by
        intro s h
        rcases Finset.mem_insert.mp h with rfl|hv
        · exact ⟨h1,le_rfl⟩
        obtain ⟨hs',hst⟩ := Finset.mem_filter.mp hv
        exact ⟨(hu s hs').1,hst.le⟩
      let D := {v : Dir d → ℕ | v (j.1,!j.2) ≤ v j}
      have he : B t = tab N t b ⁻¹' D := by
        ext ξ
        simp [B,D,signed_eq hm hlt.le,two,diff]
      unfold C
      rw [he]
      refine factor hN hm hL ha (ha.trans h1) hlt (Or.inl le_rfl) S hs (A t) ?_ D
      intro ξ ζ hξζ hξ
      have hsame (u : ℝ) (hu' : u ∈ S) : signed N a u ξ j = signed N a u ζ j :=
        same_signed hm le_rfl (hs _ hu').1 (by funext; simp [tab]) (hξζ u hu') j
      refine ⟨lt_of_lt_of_eq hξ.1 (hsame _ (Finset.mem_insert_self _ _)),?_⟩
      rintro ⟨v,hv,hve⟩
      exact hξ.2 ⟨v,hv,(hsame _ (Finset.mem_insert_of_mem hv)).symm ▸ hve⟩
    rw [hfactor]
    have h3 : 1/2 ≤ ν.real (B t) := signed_half hN hm hL (ha.trans h1) h2 j
    nlinarith [mul_le_mul_of_nonneg_left h3 (measureReal_nonneg (μ:=ν) (s:=A t))]
  have hsub : (⋃ t ∈ U, C t) ⊆ E b := by
    intro ξ hξ
    obtain ⟨t,_,h⟩ := Set.mem_iUnion₂.mp hξ
    change z < signed N a b ξ j
    rw [signed_add N a t b]
    exact lt_add_of_lt_of_nonneg h.1.1 h.2
  calc
    _ ≤ ∑ t ∈ U, ν.real (A t) :=
      (measureReal_mono first (measure_ne_top _ _)).trans (measureReal_biUnion_finset_le U A)
    _ ≤ ∑ t ∈ U, 2 * ν.real (C t) := Finset.sum_le_sum factor2
    _ = 2 * ν.real (⋃ t ∈ U, C t) := by
      rw [← Finset.mul_sum, measureReal_biUnion_finset hdis hmeas]
    _ ≤ 2 * (384 * Real.exp 1 * (b-a)^2 / z^4) :=
      mul_le_mul_of_nonneg_left ((measureReal_mono hsub).trans (signed_tail hN hm hL ha hab hz j))
        (by norm_num)
    _ = _ := by ring

end
end DistantBridge.RW
