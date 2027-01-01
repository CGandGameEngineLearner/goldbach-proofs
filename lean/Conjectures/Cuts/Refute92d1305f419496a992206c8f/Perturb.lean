import Conjectures.Cuts.Refute92d1305f419496a992206c8f.PerturbBase
import Conjectures.Cuts.Refute92d1305f419496a992206c8f.PerturbSum
import Conjectures.Cuts.Refute92d1305f419496a992206c8f.Transit
import Conjectures.Cuts.Refute92d1305f419496a992206c8f.Support

open Finset
open scoped Classical
noncomputable section
namespace AsymG
open PerturbAux

private def forward (n D : ℕ) (X : Finset ℕ) := flip n (X.image (· + D))

private lemma coreImage (n : ℕ) : B n = flip n (core n) := by
  have h : flip n (core n) ⊆ B n := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    simp only [core,band,lo,hiB,B,mem_filter,mem_Icc] at hy ⊢
    rw [show n-(n-y)=y by omega]
    exact ⟨⟨⟨by omega,by omega⟩,by omega,by omega⟩,hy.2⟩
  apply (eq_of_subset_of_card_le h _).symm
  rw [core_card, flip,card_image_of_injOn]
  intro x hx y hy hxy
  simp only [core,band,lo,hiB,mem_coe,mem_filter,mem_Icc] at hx hy
  change n-x=n-y at hxy
  omega

private lemma mirrorCount (n D : ℕ) (X : Finset ℕ) (hx : ∀ x ∈ X, x+D ≤ n) (d : ℤ) :
    cross (forward n D X) (B n) d = cross X (core n) ((D:ℤ)-d) := by
  rw [coreImage, forward, flip, flip, image_image, cross_sum, cross_sum]
  have h1 : Set.InjOn ((fun z => n-z) ∘ (· + D)) (X : Set ℕ) := by
    intro x h y h' he
    have := hx x h
    have := hx y h'
    change n-(x+D)=n-(y+D) at he
    omega
  have hl : ∀ y ∈ core n, y ≤ n := by
    intro y hy
    simp only [core,band,hiB,mem_filter,mem_Icc] at hy
    omega
  have h2 : Set.InjOn (fun z => n-z) (core n : Set ℕ) := by
    intro x h y h' he
    have := hl x h
    have := hl y h'
    change n-x=n-y at he
    omega
  rw [sum_image h1]
  refine sum_congr rfl fun x hx' => ?_
  rw [sum_image h2]
  refine sum_congr rfl fun y hy => ?_
  have := hx x hx'
  have := hl y hy
  simp only [Function.comp_apply, show (↑(n-y):ℤ)-↑(n-(x+D))=d ↔
    (y:ℤ)-x=↑D-d by omega]

private lemma driftCount (n D : ℕ) (d : ℤ) :
    drift n D d = cross (forward n D (move n D)) (B n) d -
      cross (flip n (move n D)) (B n) d := by
  have h (x : ℕ) (hx : x ∈ move n D) : x+D ≤ n := by
    simp only [move, J, lo, hiB, mem_filter, mem_Icc] at hx
    omega
  have h0 := mirrorCount n 0 (move n D) (fun x hx => by have := h x hx; omega) d
  simp only [forward, add_zero, image_id', Nat.cast_zero, zero_sub] at h0
  rw [drift, mirrorCount n D _ h, h0]

private lemma bitDiff (X Y : Finset ℕ) (x : ℕ) : |bit X x-bit Y x| ≤ 1 := by
  unfold bit
  split_ifs <;> norm_num

private lemma sameOutside {X Y : Finset ℕ} (hy : Y ⊆ X) (f : ℕ → ℕ)
    {x : ℕ} (h : x ∉ (X \ Y).image f) : x ∈ X.image f ↔ x ∈ Y.image f := by
  refine ⟨fun hx => ?_, fun hx => image_subset_image hy hx⟩
  obtain ⟨y,hy',rfl⟩ := mem_image.mp hx
  by_cases he : y ∈ Y
  · exact mem_image_of_mem f he
  exact (h (mem_image_of_mem f (mem_sdiff.mpr ⟨hy',he⟩))).elim

private lemma outsideR (n D : ℕ) (C : Finset ℕ) {x : ℕ} (hx : x ∉ noise n D C) :
    bit (nextC n D C) x - bit (B n) x =
      bit (forward n D (move n D)) x - bit (flip n (move n D)) x := by
  have hk : keep n D C ⊆ move n D := filter_subset _ _
  simp only [noise,mem_union,mem_sdiff,not_or] at hx
  have hcb : x ∈ C ↔ x ∈ B n := by tauto
  have hm : x ∈ flip n (move n D) ↔ x ∈ flip n (keep n D C) :=
    sameOutside hk (fun z => n-z) hx.2.1
  have hp : x ∈ forward n D (move n D) ↔ x ∈ forward n D (keep n D C) := by
    have h := hx.2.2
    unfold flip at h
    rw [image_image] at h
    unfold forward flip
    rw [image_image,image_image]
    exact sameOutside hk _ h
  have h1 : x ∈ flip n (keep n D C) → x ∈ C := fun h => (direct C).1 h
  have h2 : x ∈ forward n D (keep n D C) → x ∉ C :=
    fun h => disjoint_left.mp (direct C).2 h
  change bit ((C \ flip n (keep n D C)) ∪ forward n D (keep n D C)) x - _ = _
  simp only [bit, mem_union, mem_sdiff, hp, hm, ← hcb]
  by_cases hc : x ∈ C
  · have h' : x ∉ forward n D (keep n D C) := fun he => h2 he hc
    simp only [hc, h', or_false, true_and, ite_false, ite_true]
    split_ifs <;> norm_num
  have h' : x ∉ flip n (keep n D C) := fun he => hc (h1 he)
  simp [hc, h']

private lemma points (n D : ℕ) (C : Finset ℕ) (x : ℕ) :
    |bit (nextC n D C) x - bit (B n) x| ≤ bit (whole n D C) x ∧
    |bit (nextC n D C) x - bit (B n) x -
      (bit (forward n D (move n D)) x - bit (flip n (move n D)) x)| ≤
      4 * bit (noise n D C) x := by
  constructor
  · by_cases h : x ∈ whole n D C
    · rw [show bit (whole n D C) x = 1 by simp [bit,h]]
      exact bitDiff _ _ _
    have hv := h
    simp only [whole, mem_union, not_or] at h
    rw [outsideR n D C h.1]
    simp [bit, forward, h.2.1, h.2.2,hv]
  · by_cases h : x ∈ noise n D C
    · refine (abs_sub _ _).trans ?_
      rw [show bit (noise n D C) x = 1 by simp [bit,h]]
      exact (add_le_add (bitDiff _ _ _) (bitDiff _ _ _)).trans (by norm_num)
    rw [outsideR n D C h, sub_self, abs_zero]
    simp [bit, h]

theorem perturb {n D : ℕ} (g : Room n) (s : Step n D) {C : Finset ℕ} (ha : admissible n C) (d : ℤ) :
    let Y := nextC n D C
    let R := noise n D C
    let V := whole n D C
    |cross Y Y d - cross (B n) (B n) d - (drift n D d + drift n D (-d))| ≤
      cross V V d + 4*cross R (B n) d + 4*cross R (B n) (-d) := by
  intro Y R V
  let U := V ∪ range (n+1)
  have hv : V ⊆ U := subset_union_left
  have hy : Y ⊆ U := by
    intro x hx
    have h := (mem_Icc.mp (mem_filter.mp ((transit g s ha).1.1.1 hx)).1).2
    exact mem_union_right _ (mem_range.mpr (Nat.lt_succ_of_le h))
  have hb : B n ⊆ U := by
    intro x hx
    have h := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hx).1).1).2
    exact mem_union_right _ (mem_range.mpr (Nat.lt_succ_of_le h))
  have hr : R ⊆ U := Subset.trans subset_union_left hv
  have hm : flip n (move n D) ⊆ U :=
    Subset.trans (Subset.trans subset_union_left subset_union_right) hv
  have hp : forward n D (move n D) ⊆ U :=
    Subset.trans (Subset.trans subset_union_right subset_union_right) hv
  rw [driftCount, driftCount]
  exact PerturbAux.bound d hy hb hp hm hv hr (points n D C)

end AsymG
