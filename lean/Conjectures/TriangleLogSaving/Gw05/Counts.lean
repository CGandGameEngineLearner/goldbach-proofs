import Mathlib
import Conjectures.TriangleLogSaving.Gw05.Geometry

namespace GW5
open Finset
open scoped Classical

private theorem splitResidue (i t : ℕ) (hd : Disjoint K (shift X t)) :
    ((K ∪ shift X t).filter fun z => z % (2*m) = i).card =
    (K.filter fun z => z % (2*m) = i).card +
    (X.filter fun x => (x+t) % (2*m) = i).card := by
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter hd)]
  unfold shift
  have hi : Function.Injective (fun x : ℕ => x+t) := fun _ _ he => Nat.add_right_cancel he
  rw [filter_image, card_image_of_injective _ hi]

theorem mods : ∀ i ∈ Finset.range (2*m),
    (S.filter fun x => x % (2*m) = i).card =
    (T.filter fun x => x % (2*m) = i).card := by
  intro i _
  have hab : Nat.ModEq (2*m) a b := by unfold Nat.ModEq; rfl
  have he (x : ℕ) : (x+a) % (2*m) = (x+b) % (2*m) := hab.add_left x
  rw [S, T, splitResidue i a KdisA, splitResidue i b KdisB]
  simp only [he]

-- Outside offsets 0 and 10, a point over y ∈ A can only lie in the common part K.
private theorem atOffset
    (h : ∀ x ∈ X, ∀ y ∈ A, y % m = (x+b) % m → y = x+b)
    {y z : ℕ} {j : ℤ} (hy : y ∈ A) (hd : (z : ℤ) - y = j*m)
    (h0 : j ≠ 0) (h10 : j ≠ 10) : z ∈ S ↔ z ∈ T := by
  have hym : Nat.ModEq m y z := Nat.modEq_iff_dvd.mpr ⟨j, hd.trans (mul_comm _ _)⟩
  simp only [S, T, mem_union]
  constructor
  · rintro (hk | ha)
    · exact Or.inl hk
    · unfold shift at ha
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
      have hab : Nat.ModEq m a b := by unfold Nat.ModEq; rfl
      have hyb := h x hx y hy (hym.trans (hab.add_left x))
      exfalso
      apply h10
      rw [hyb] at hd
      unfold a b m at hd
      omega
  · rintro (hk | hb)
    · exact Or.inl hk
    · unfold shift at hb
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hb
      have hyb := h x hx y hy hym
      exfalso
      apply h0
      rw [hyb, sub_self] at hd
      unfold m at hd
      omega

theorem counts (h : ∀ x ∈ X, ∀ y ∈ A, y % m = (x+b) % m → y = x+b) :
    ∀ j : ℤ, Odd j ∨ (j ≠ 0 ∧ 8*j.natAbs*m ≤ n) →
      count A S (j*m) = count A T (j*m) := by
  intro j hj
  have hs : j ≠ 0 ∧ j ≠ 10 := by
    rcases hj with ⟨k, hk⟩ | ⟨hne, hle⟩
    · omega
    · refine ⟨hne, ?_⟩
      rintro rfl
      exact (show ¬ 8*(10 : ℤ).natAbs*m ≤ n by decide) hle
  unfold count
  apply congrArg Finset.card
  ext p
  simp only [mem_filter, mem_product]
  constructor
  · rintro ⟨⟨hy, hz⟩, hd⟩
    exact ⟨⟨hy, (atOffset h hy hd hs.1 hs.2).mp hz⟩, hd⟩
  · rintro ⟨⟨hy, hz⟩, hd⟩
    exact ⟨⟨hy, (atOffset h hy hd hs.1 hs.2).mpr hz⟩, hd⟩

theorem adjacent (h : ∀ x ∈ X, ∀ y ∈ A, y % m = (x+b) % m → y = x+b) :
    ∀ x ∈ A, (x+m ∈ S ↔ x+m ∈ T) ∧ (x-m ∈ S ↔ x-m ∈ T) := by
  intro x hx
  have hI : x ∈ I := (mem_filter.mp hx).1
  have hlo : n ≤ 4*x := (mem_filter.mp hI).2.1
  have hmx : m ≤ x := by
    unfold n at hlo
    unfold m
    omega
  constructor
  · exact atOffset h (z := x+m) (j := 1) hx (by omega) (by decide) (by decide)
  · exact atOffset h (z := x-m) (j := -1) hx (by omega) (by decide) (by decide)

end GW5
