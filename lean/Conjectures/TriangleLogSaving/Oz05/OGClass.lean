import Conjectures.TriangleLogSaving.Oz05.OGCalc
import Conjectures.TriangleLogSaving.Oz04.ZReady
import Conjectures.TriangleLogSaving.Oz04.ZLower

namespace OZG
open Finset OV03
open scoped Classical

noncomputable def starFix := (OU02.fixes.filter fun C => C ⊆ OU02.r 165).filter fun C => 50 ∈ C

def strong (H : Rows) :=
  ∀ C ∈ PairErasure.M ∪ H, ∀ w v : ℕ → ℝ, good w → good v →
    (∀ U ∈ (PairErasure.M ∪ H).erase C, (PairErasure.obs U w)^2 = (PairErasure.obs U v)^2) →
    ∀ x ∈ D, w x = v x

def posSafe (H : Rows) :=
  ∀ C ∈ PairErasure.M ∪ H, Z4.uniqueOn ((PairErasure.M ∪ H).erase C)

def conclusion := strong starFix ∧ ∀ H ∈ Z4.mixed, posSafe H → strong H

theorem ready_of_safe {H : Rows} (hm : H ∈ Z4.mixed) (hp : posSafe H) : H ∈ Z4.ready3 := by
  refine mem_filter.mpr ⟨hm,?_⟩
  intro P hP
  obtain ⟨sub,sz⟩ := mem_powersetCard.mp hP
  obtain ⟨fresh,ht⟩ := mem_powersetCard.mp (mem_filter.mp hm).1
  have exc : ¬ H ⊆ P := by
    intro h
    have le := card_le_card h
    omega
  obtain ⟨C,hC,hn⟩ := not_subset.mp exc
  have eq : P = H.erase C := by
    apply eq_of_subset_of_card_le
    · intro U hu
      refine mem_erase.mpr ⟨?_,sub hu⟩
      exact fun a => hn (a ▸ hu)
    · rw [card_erase_of_mem hC,sz,ht]
  have ne : C ∉ PairErasure.M := by
    rw [← OU02.original]
    exact (mem_filter.mp (fresh hC)).2.2.2.1
  have er : (PairErasure.M ∪ H).erase C = PairErasure.M ∪ P := by
    rw [eq]
    ext U
    simp only [mem_erase,mem_union]
    by_cases a : U = C
    · simp [a,ne]
    simp [a]
  have hu := hp C (mem_union_right _ hC)
  rw [er] at hu
  exact hu

set_option maxRecDepth 32768 in
set_option maxHeartbeats 30000000 in
private theorem enumerate : ∀ b ∈ range 3, ∀ k ∈ Z4.pool b, k ∈ candidate b ∨
    ∃ i ∈ range 181, (Z4.failMask b k).testBit i = true := by decide +kernel

set_option maxRecDepth 16384 in
theorem range_fix : ∀ b ∈ range 3, ∀ k ∈ candidate b,
    k < 42 ∧ k ≠ Z4.first b ∧ k ≠ Z4.second b := by decide +kernel

set_option maxRecDepth 32768 in
set_option maxHeartbeats 20000000 in
theorem star_exact : starFix = Z4.pack 0 25 := by
  unfold starFix
  rw [fix_eq]
  decide +kernel

theorem finish (solve : ∀ b ∈ range 3, ∀ k ∈ candidate b, strong (Z4.pack b k)) :
    conclusion := by
  constructor
  · rw [star_exact]
    exact solve 0 (by decide) 25 (by decide)
  intro H hm hp
  have h := ready_of_safe hm hp
  rw [Z4.ready_eq] at h
  obtain ⟨b,hb,himg⟩ := mem_biUnion.mp h
  obtain ⟨k,hk,rfl⟩ := mem_image.mp himg
  rcases enumerate b hb k hk with ok|⟨i,hi,failed⟩
  · exact solve b hb k ok
  have bad := Z4.lower (mem_range.mp hb) hk (mem_range.mp hi) failed
  obtain ⟨hi,hne⟩ := mem_filter.mp bad
  exact False.elim (hne (hp _ hi))

end OZG
