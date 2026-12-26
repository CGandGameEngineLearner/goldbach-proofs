import Conjectures.TriangleLogSaving.Oy02.Defs

namespace F.OX
open Finset
open scoped Classical

def passiveSet : List ℕ := [4690,2672,849,4117] ++ group 17 ++ group 22 ++ group 23 ++ group 25

theorem passive_subset {i j u v : ℕ} (hp : Params i j u v) :
    passive i j u v ⊆ passiveSet.toFinset := by
  obtain ⟨hi,hj,hu,hv,_⟩ := hp
  intro x hx
  simp only [passive,mem_insert,mem_singleton] at hx
  simp only [List.mem_toFinset,passiveSet,List.mem_append,List.mem_cons,List.not_mem_nil]
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [hi,hj,hu,hv]

def ccode (n : ℕ) := if lawWt (extra n) ≤ 85 then extra n else extra n ^^^ F.full

theorem cut_paint (n : ℕ) : cut n = paint (ccode n) := by
  unfold cut ccode
  rw [lawWt_eq]
  split
  · rfl
  ext x
  by_cases hd : x ∈ D
  · have ht : F.full.testBit x = true := by
      rw [F.full,Nat.testBit_two_pow_sub_one]
      exact decide_eq_true (mem_range.mp hd)
    simp [paint,Nat.testBit_xor,ht,hd]
  · simp [paint,hd]

set_option maxHeartbeats 20000000 in
set_option maxRecDepth 32768 in
private theorem separate_codes : ∀ a ∈ passiveSet,
    (∀ b ∈ passiveSet, a ≠ b → Family.different (ccode a) (ccode b) = true) ∧
    (∀ k ∈ [7,11], ∀ j ∈ range 2, Family.different (word k j) (ccode a) = true) := by
  decide +kernel

theorem cut_inj : Set.InjOn cut (passiveSet.toFinset : Set ℕ) := by
  intro a ha b hb e
  by_contra ne
  rw [cut_paint,cut_paint] at e
  exact Family.different_ok ((separate_codes a (List.mem_toFinset.mp ha)).1 b
    (List.mem_toFinset.mp hb) ne) false false e

theorem disjointCouple {k : ℕ} (hk : k = 7 ∨ k = 11) :
    Disjoint (couple k) (passiveSet.toFinset.image cut) := by
  apply disjoint_left.mpr
  intro C hc hc'
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hc
  obtain ⟨a,ha,e⟩ := mem_image.mp hc'
  rw [cut_paint] at e
  exact Family.different_ok ((separate_codes a (List.mem_toFinset.mp ha)).2 k
    (by simpa using hk) j hj) false false e.symm

private theorem ranges : (∀ i ∈ group 17, 1848 ≤ i ∧ i ≤ 1856) ∧
    (∀ j ∈ group 22, 2294 ≤ j ∧ j ≤ 3095 ∧ j ≠ 2672) ∧
    (∀ u ∈ group 23, 3090 ≤ u ∧ u ≤ 4478 ∧ (u < 4117 ∨ 4226 < u) ∧ u ≠ 3095) ∧
    (∀ v ∈ group 25, 4219 ≤ v ∧ v ≤ 4226) := by decide +kernel

theorem passive_card {i j u v : ℕ} (hp : Params i j u v) : (passive i j u v).card = 8 := by
  obtain ⟨hi,hj,hu,hv,_⟩ := hp
  have ai := ranges.1 _ hi
  have aj := ranges.2.1 _ hj
  have au := ranges.2.2.1 _ hu
  have av := ranges.2.2.2 _ hv
  have hju : j ≠ u := by
    have h : ∀ j ∈ group 22, j ≤ 3085 ∨ j = 3095 := by decide +kernel
    have := h j hj
    omega
  have hd : ([4690,2672,i,849,j,u,v,4117] : List ℕ).Nodup := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,
      or_false,not_false_eq_true,and_true,not_or]
    all_goals first | omega | grind
  simpa [passive] using List.toFinset_card_of_nodup hd

theorem deck_card {k i j u v : ℕ} (hk : k = 7 ∨ k = 11) (hp : Params i j u v) :
    (deck k i j u v).card = 10 := by
  have h := passive_subset hp
  have hin : Set.InjOn cut (passive i j u v : Set ℕ) := fun _ ha _ hb => cut_inj (h ha) (h hb)
  rw [deck,card_union_of_disjoint (Disjoint.mono_right (image_mono cut h) (disjointCouple hk)),
    card_image_of_injOn hin,passive_card hp,
    (sample_checked k (List.mem_range.mpr (by omega))).2.1]

end F.OX
