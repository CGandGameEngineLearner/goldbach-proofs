import Conjectures.Collatz.InverseWindowShift.Radius.Cover

/- Count exceptional suffixes by their starting values. The fibre
before each such value has a prescribed weight k-u, with u ≥ r. -/
namespace IRAD
open Finset Branch26 IEB

variable {k l n z r : ℕ}

theorem pre_card (S : Finset ℕ) (hs : ∀ x ∈ S, X n x = z) :
    S.card ≤ 2^n := by
  induction n generalizing z S with
  | zero =>
    rw [pow_zero]
    have ht : S ⊆ {z} := fun x hx => mem_singleton.mpr (hs x hx)
    simpa using card_le_card ht
  | succ n ih =>
    let f (w : ℕ) := S.filter fun x => X n x = w
    have H (w : ℕ) : (f w).card ≤ 2^n :=
      ih (z:=w) (f w) fun _ hx => (mem_filter.mp hx).2
    have sub : S ⊆ f (2*z) ∪ f ((2*z-1)/3) := by
      intro x hx
      have he := hs x hx
      rw [xs,T] at he
      simp only [f,mem_union,mem_filter,hx,true_and]
      split at he <;> omega
    rw [pow_succ,mul_two]
    exact (card_le_card sub).trans ((card_union_le _ _).trans (Nat.add_le_add (H _) (H _)))

theorem groups (hr : 2*r ≤ l) (k z : ℕ) :
    ∃ S : Finset ℕ, S.card ≤ 4^r ∧
      (∀ w ∈ S, 0 < w ∧ r ≤ W (2*r) w ∧ W (2*r) w ≤ k ∧
        (0 < k - W (2*r) w → w % 3 ≠ 0)) ∧
      (dense k l z r).card ≤ ∑ w ∈ S, F (k-W (2*r) w) (l-2*r) w := by
  let d := l-2*r
  let S := (dense k l z r).image (X d)
  have step (x : ℕ) (hx : x ∈ dense k l z r) :
      0 < x ∧ X (2*r) (X d x) = z ∧ W d x + W (2*r) (X d x) = k ∧ W d x + r ≤ k := by
    obtain ⟨hf,hw⟩ := mem_filter.mp hx
    obtain ⟨hp,hx',hm⟩ := in_fibre.mp hf
    rw [← Nat.sub_add_cancel hr] at hx' hm
    exact ⟨hp,(block d (2*r) x).1.symm.trans hx',
      (block d (2*r) x).2.symm.trans hm,hw⟩
  refine ⟨S,?_,?_,?_⟩
  · rw [show (4:ℕ) = 2^2 by decide,← pow_mul]
    apply pre_card (z:=z)
    intro w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    exact (step _ hx).2.1
  · intro w hw
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hw
    obtain ⟨hp,_,ha,hb⟩ := step _ hx
    exact ⟨xpos d hp,by omega,by omega,fun h => oddUnit (by omega : 0 < W d x)⟩
  · have sub : dense k l z r ⊆ S.biUnion fun w => fibre (k-W (2*r) w) d w := by
      intro x hx
      obtain ⟨hp,_,ha,_⟩ := step _ hx
      exact mem_biUnion.mpr ⟨X d x,mem_image_of_mem _ hx,
        in_fibre.mpr ⟨hp,rfl,by omega⟩⟩
    exact (card_le_card sub).trans card_biUnion_le

end IRAD
