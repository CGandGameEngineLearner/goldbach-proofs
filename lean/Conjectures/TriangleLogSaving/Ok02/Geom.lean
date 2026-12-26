import Conjectures.TriangleLogSaving.Ok02.Masks

noncomputable section
namespace OK2
open Finset

private def side (i : ℕ) := D.filter (fun x => (bits i).testBit x = true)
private def mark (i : ℕ) : ℕ := ∑ x ∈ side i, 2^x

set_option maxRecDepth 32768 in
set_option maxHeartbeats 100000000 in
private lemma rowFacts : (∀ i ∈ N, (side i).card ≤ 40) ∧
    (N.image mark).card = N.card := by decide +kernel

private lemma side_eq {i : ℕ} (hi : i ∈ N) : side i = R i := by
  ext x
  rw [side,mem_filter]
  exact ⟨fun h => (bits_spec hi h.1).mp h.2,
    fun h => ⟨mask_subset hi h,(bits_spec hi (mask_subset hi h)).mpr h⟩⟩

private lemma mass {m : ℕ → ℝ} {i : ℕ} (hi : i ∈ N) (h : lin (R i) m = 0) :
    (∑ x ∈ D, m x) = 2 * ∑ x ∈ R i, m x := by
  have hs : D.filter (fun x => x ∈ R i) = R i :=
    (filter_mem_eq_inter ..).trans (inter_eq_right.mpr (mask_subset hi))
  apply sub_eq_zero.mp
  calc
    _ = lin (R i) m := by
      unfold lin
      rw [← hs, sum_filter, mul_sum, ← sum_sub_distrib]
      apply sum_congr rfl
      intro x _
      rw [hs]
      by_cases hx : x ∈ R i <;> simp [hx] <;> ring
    _ = 0 := h

private lemma strictMass {m : ℕ → ℝ} (hm : ∀ x ∈ D, 0 < m x)
    {A B : Finset ℕ} (hab : A ⊆ B) (hb : B ⊆ D) (hne : A ≠ B) :
    ∑ x ∈ A, m x < ∑ x ∈ B, m x := by
  have hex : ∃ x ∈ B, x ∉ A := by
    by_contra! h
    exact hne (Subset.antisymm hab (fun x hx => h x hx))
  obtain ⟨x,hx,ha⟩ := hex
  have hp : 0 < ∑ u ∈ B \ A, m u :=
    sum_pos' (fun u hu => (hm u (hb (mem_sdiff.mp hu).1)).le)
      ⟨x,mem_sdiff.mpr ⟨hx,ha⟩,hm x (hb hx)⟩
  have he := sum_sdiff hab (f := m)
  linarith

private lemma score (q : Finset ℕ) (hc : q.card = 4) (m : ℕ → ℝ) (x : ℕ) :
    (∑ i ∈ q, if x ∈ R i then -m x else m x) =
      4 * m x - 2 * ((q.filter fun i => x ∈ R i).card : ℝ) * m x := by
  calc
    _ = ∑ i ∈ q, (m x - (if x ∈ R i then 2*m x else 0)) := by
      apply sum_congr rfl
      intro i _
      by_cases h : x ∈ R i <;> simp [h] <;> ring
    _ = _ := by
      rw [sum_sub_distrib,← sum_filter,sum_const,sum_const,hc]
      simp only [nsmul_eq_mul,Nat.cast_ofNat]
      ring

set_option maxRecDepth 16384 in
set_option maxHeartbeats 7000000 in
lemma necessary {q : Finset ℕ} (h : q ∈ quads R) :
    dense q ∧ ∀ i ∈ q, ∀ j ∈ q, i ≠ j → cross i j := by
  classical
  obtain ⟨hq,m,hm,hm0⟩ := mem_filter.mp h
  obtain ⟨sub,hc⟩ := mem_powersetCard.mp hq
  have bound : (q.biUnion R).card ≤ 160 := by
    calc
      _ ≤ ∑ i ∈ q, (R i).card := card_biUnion_le
      _ ≤ ∑ _i ∈ q, (40 : ℕ) := sum_le_sum fun i hi => by
        rw [← side_eq (sub hi)]
        exact rowFacts.1 i (sub hi)
      _ = 160 := by simp [hc]
  obtain ⟨u,hu,miss⟩ : ∃ u ∈ D, u ∉ q.biUnion R := by
    by_contra! he
    have hl := card_le_card (show D ⊆ q.biUnion R from fun x hx => he x hx)
    rw [show D.card = 171 from card_range _] at hl
    omega
  have out : ∀ i ∈ q, u ∉ R i := fun i hi hu' => miss (mem_biUnion.mpr ⟨i,hi,hu'⟩)
  constructor
  · by_contra hn
    have upper (x : ℕ) (hx : x ∈ D) : ((q.filter fun i => x ∈ R i).card : ℝ) ≤ 2 := by
      have lt : ¬ 3 ≤ (q.filter fun i => x ∈ R i).card := fun h3 => hn ⟨x,hx,h3⟩
      exact_mod_cast (show (q.filter fun i => x ∈ R i).card ≤ 2 by omega)
    have he : (∑ i ∈ q, lin (R i) m) = 0 := sum_eq_zero hm0
    unfold lin at he
    rw [sum_comm] at he
    refine (ne_of_gt ?_) he
    apply sum_pos'
    · intro x hx
      rw [score q hc m x]
      nlinarith [mul_le_mul_of_nonneg_right (upper x hx) (hm x hx).le]
    · refine ⟨u,hu,?_⟩
      apply sum_pos
      · intro i hi
        rw [if_neg (out i hi)]
        exact hm u hu
      · exact card_pos.mp (by omega)
  · have anti : ∀ i ∈ q, ∀ j ∈ q, i ≠ j → ¬ R i ⊆ R j := by
      intro i hi j hj ne ss
      have neq : R i ≠ R j := by
        intro eq
        exact ne (injOn_of_card_image_eq rowFacts.2 (sub hi) (sub hj)
          (show mark i = mark j by unfold mark; rw [side_eq (sub hi),side_eq (sub hj),eq]))
      have hl := strictMass hm ss (mask_subset (sub hj)) neq
      linarith [mass (sub hi) (hm0 i hi),mass (sub hj) (hm0 j hj)]
    intro i hi j hj ne
    refine ⟨?_,anti i hi j hj ne,anti j hj i hi (Ne.symm ne)⟩
    intro dis
    have neq : R i ∪ R j ≠ D := by
      intro eq
      have hmem : u ∈ R i ∪ R j := eq.symm ▸ hu
      exact (mem_union.mp hmem).elim (out i hi) (out j hj)
    have hl := strictMass hm (union_subset (mask_subset (sub hi)) (mask_subset (sub hj))) (Subset.refl D) neq
    rw [sum_union dis] at hl
    linarith [mass (sub hi) (hm0 i hi),mass (sub hj) (hm0 j hj)]
end OK2
