import Mathlib

namespace PI8AProofPI8Reduction
open Finset
open scoped Classical
noncomputable section

variable {X : Type} [Fintype X]
abbrev Y (X : Type) := Finset (X × Bool)
abbrev F (X : Type) := X → Bool
abbrev Tab (X : Type) := Y X → F X → ℝ
abbrev fits (s : Y X) (h : F X) := ∀ z ∈ s, h z.1 = z.2
abbrev realS (H : Set (F X)) (s : Y X) := ∃ h ∈ H, fits s h
def W (H : Set (F X)) (k : ℕ) (w : Tab X) : Prop :=
  (∀ U h, 0 ≤ w U h) ∧ (∀ U, ∑ h, w U h = 1) ∧
  ∀ s, realS H s → (1:ℝ) ≤ ∑ U ∈ s.powerset.filter (fun U => U.card ≤ k),
    ∑ h, if fits s h then w U h else 0

variable {H : Set (F X)} {k : ℕ}
theorem half {w z : Tab X} (hw : W H k w) (hz : W H k z) :
    W H k (fun U h => (w U h + z U h) / 2) := by
  refine ⟨fun U h => by linarith [hw.1 U h, hz.1 U h], fun U => ?_, fun s hs => ?_⟩
  · rw [← Finset.sum_div, Finset.sum_add_distrib, hw.2.1, hz.2.1]
    norm_num
  · have split (U : Y X) (h : F X) :
        (if fits s h then (w U h + z U h) / 2 else 0) =
          ((if fits s h then w U h else 0) + (if fits s h then z U h else 0)) / 2 := by
      split_ifs <;> ring
    simp only [split, ← Finset.sum_div, Finset.sum_add_distrib]
    linarith only [hw.2.2 s hs, hz.2.2 s hs]

theorem maximal (nonempty : ∃ w, W H k w) :
    ∃ w, W H k w ∧ ∀ z, W H k z → ∀ U h, 0 < z U h → 0 < w U h := by
  let supp := fun w : Tab X => univ.filter fun i : Y X × F X => 0 < w i.1 i.2
  let P := fun n : ℕ => ∃ w, W H k w ∧ (supp w).card = n
  have ex : ∃ n, P n := by
    obtain ⟨v,hv⟩ := nonempty
    exact ⟨_,v,hv,rfl⟩
  have bound : ∀ n, P n → n ≤ Fintype.card (Y X × F X) := by
    rintro _ ⟨v,_,rfl⟩
    exact card_le_univ _
  let A := (range (Fintype.card (Y X × F X) + 1)).filter P
  have mem (n : ℕ) : n ∈ A ↔ P n := by
    simp only [A,mem_filter,mem_range]
    exact ⟨And.right, fun hn => ⟨Nat.lt_succ_of_le (bound n hn), hn⟩⟩
  have ne : A.Nonempty := ex.imp fun n hn => (mem n).mpr hn
  obtain ⟨n,hn,hm⟩ := Finset.exists_max_image A id ne
  obtain ⟨w,hw,eq⟩ := (mem n).mp hn
  refine ⟨w,hw,fun z hz U h hp => ?_⟩
  let v : Tab X := fun u g => (w u g + z u g) / 2
  have hv : W H k v := half hw hz
  have le : (supp v).card ≤ (supp w).card := by
    rw [eq]
    exact hm _ ((mem _).mpr ⟨v,hv,rfl⟩)
  have sub : supp w ⊆ supp v := by
    intro i hi
    have hi' : 0 < w i.1 i.2 := (mem_filter.mp hi).2
    refine mem_filter.mpr ⟨mem_univ _, ?_⟩
    change 0 < (w i.1 i.2 + z i.1 i.2) / 2
    linarith [hz.1 i.1 i.2]
  have hi : (U,h) ∈ supp v := mem_filter.mpr ⟨mem_univ _, by
    change 0 < (w U h + z U h) / 2
    linarith [hw.1 U h]⟩
  rw [← Finset.eq_of_subset_of_card_le sub le] at hi
  exact (mem_filter.mp hi).2



end
end PI8AProofPI8Reduction

set_option maxHeartbeats 1900000 in
theorem Conjectures.SampleCompression.MaximumFeasibleTableSupport : (by
  classical
  exact ∀ (X : Type) [Fintype X] (H : Set (X → Bool)) (k : ℕ),
    let Y := Finset (X × Bool)
    let F := X → Bool
    let fit := fun (s : Y) (h : F) => ∀ z ∈ s, h z.1 = z.2
    let real := fun s : Y => ∃ h ∈ H, fit s h
    let W := fun w : Y → F → ℝ =>
      (∀ U h, 0 ≤ w U h) ∧ (∀ U, ∑ h, w U h = 1) ∧
      ∀ s, real s → (1:ℝ) ≤ ∑ U ∈ s.powerset.filter (fun U => U.card ≤ k),
        ∑ h, if fit s h then w U h else 0
    (∃ w, W w) → ∃ w, W w ∧ ∀ z, W z → ∀ U h, 0 < z U h → 0 < w U h) := by
  classical
  intro X ix H k
  exact PI8AProofPI8Reduction.maximal (H:=H) (k:=k)
