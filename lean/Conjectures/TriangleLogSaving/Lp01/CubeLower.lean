import Conjectures.TriangleLogSaving.Lp01.Cube
import Conjectures.TriangleLogSaving.Lp01.Affine

namespace LP01
open Finset

lemma side_in_cube (S T : Fin 12 → Finset ℕ) (q : Finset (Fin 12)) :
    side S T q ∈ cube S T :=
  mem_image.mpr ⟨q,mem_powerset.mpr (subset_univ _),rfl⟩

lemma b_lt_two (S : Finset ℕ) (h : ℕ) : b S h < 2 := Nat.mod_lt _ (by decide)

variable {S T : Fin 12 → Finset ℕ}
  (hrow : ∀ i, S i ⊆ A ∧ T i ⊆ A ∧ Disjoint (S i) (T i) ∧ same (S i) (T i) ∧
    G (S i) = G (T i)+1)
  (hd : ∀ i j, i ≠ j → Disjoint (S i ∪ T i) (S j ∪ T j))

include hd in
lemma side_parity (q r : Finset (Fin 12)) (a : ℕ) :
    (χ (side S T q) a + χ (side S T r) a) % 2 =
    (χ (side S T ((q \ r) ∪ (r \ q))) a + χ (side S T ∅) a) % 2 := by
  by_cases h : ∃ i, a ∈ S i ∪ T i
  · obtain ⟨i,hi⟩ := h
    simp only [χ,side_mem hd hi,mem_union,mem_sdiff,notMem_empty,ite_false]
    by_cases hq : i ∈ q <;> by_cases hr : i ∈ r <;> simp [hq,hr,add_comm]
    omega
  · have hn (v : Finset (Fin 12)) : a ∉ side S T v := by
      intro hv
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hv
      apply h
      refine ⟨i,?_⟩
      split at hi
      · exact mem_union_left _ hi
      · exact mem_union_right _ hi
    simp only [χ,hn,ite_false]

include hrow hd in
lemma side_injective {U : Finset ℕ} (hok : ok (cube S T) U)
    {q r : Finset (Fin 12)}
    (hb : ∀ h ∈ U, b (side S T q) h = b (side S T r) h) : q = r := by
  let t := (q \ r) ∪ (r \ q)
  have he : ∀ h ∈ U, b (side S T t) h = b (side S T ∅) h := by
    intro h hh
    have hsum := b_add (side_sub hrow q) (side_sub hrow r)
      (side_sub hrow t) (side_sub hrow ∅) (fun a _ => side_parity hd q r a) h
    have hq := hb h hh
    have ht := b_lt_two (side S T t) h
    have h0 := b_lt_two (side S T ∅) h
    omega
  have hg := hok _ (side_in_cube S T t) _ (side_in_cube S T ∅) (side_same hrow hd t) he
  rw [side_G hrow hd,side_G hrow hd,card_empty] at hg
  have ht := card_eq_zero.mp (Nat.add_left_cancel hg)
  ext i
  have hn : i ∉ t := by rw [ht]; simp
  simp only [t,mem_union,mem_sdiff] at hn
  exact ⟨fun hq => Classical.byContradiction fun hr => hn (Or.inl ⟨hq,hr⟩),
    fun hr => Classical.byContradiction fun hq => hn (Or.inr ⟨hr,hq⟩)⟩

include hrow hd in
theorem cube_lower {U : Finset ℕ} (hok : ok (cube S T) U) : 12 ≤ U.card := by
  let code (q : Finset (Fin 12)) := U.filter fun h => b (side S T q) h = 1
  have hl : (univ : Finset (Fin 12)).powerset.card ≤ U.powerset.card := by
    apply card_le_card_of_injOn code
    · intro q _
      exact mem_powerset.mpr (filter_subset _ _)
    · intro q _ r _ he
      apply side_injective hrow hd hok
      intro h hh
      have hm : h ∈ code q ↔ h ∈ code r := by rw [he]
      simp only [code,mem_filter,hh,true_and] at hm
      have hq := b_lt_two (side S T q) h
      have hr := b_lt_two (side S T r) h
      omega
  rw [card_powerset,card_powerset,card_univ,Fintype.card_fin] at hl
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hl

end LP01
