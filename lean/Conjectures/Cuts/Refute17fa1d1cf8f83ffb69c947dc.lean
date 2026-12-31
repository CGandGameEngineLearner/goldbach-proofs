import Mathlib

theorem Conjectures.Cuts.Refute17fa1d1cf8f83ffb69c947dc : ¬ (open scoped Classical in
∀ p a : ℕ, p.Prime → 3 ≤ p → 1 ≤ a →
let n := p^a
let I := Finset.range n
let D := fun (u : ℕ → ℤ) (b h : ℕ) =>
 ∑ x ∈ I, ∑ y ∈ I, ∑ z ∈ I,
 if (x+(b-1)*y) % n = (h+b*z) % n then u x*u y*u z else 0
let M := fun (u : ℕ → ℤ) (i r : ℕ) =>
 ∑ x ∈ I, if x % (p^i) = r % (p^i) then u x else 0
let L := fun (u : ℕ → ℤ) (i r : ℕ) => (p:ℤ)*M u i r - M u (i-1) r
let levels := Finset.Icc 1 a
let act := fun u : ℕ → ℤ => levels.filter fun i => ∃ x ∈ I, L u i x ≠ 0
∀ S J : Finset ℕ, S ⊆ levels → J ⊆ Finset.Ico 1 a →
 (∀ u v : ℕ → ℤ, (∀ x ∈ I, 0 ≤ u x ∧ 0 ≤ v x) →
   act u = S → act v = S →
   (∀ h ∈ I, D u 2 h = D v 2 h) →
   (∀ j ∈ J, ∀ h ∈ I, D u (p^j) h = D v (p^j) h) →
   ∀ z : ℤ, (∀ x ∈ I, u x ≤ z) ↔ (∀ x ∈ I, v x ≤ z)) ↔
 (∀ i ∈ S, (∃ k ∈ S, i < k) → ∃ j ∈ J, i+j ∈ S)) := by
  intro h
  have ht := h 3 1 (by decide) (by decide) (by decide) {0, 1} ∅
  have he := ht.mp (by
    intro hS
    have bad := hS (show 0 ∈ ({0,1} : Finset ℕ) by decide)
    exact False.elim ((show 0 ∉ Finset.Icc 1 1 by decide) bad))
  obtain ⟨j,hj,_⟩ := he 0 (by decide) ⟨1, by decide, by decide⟩
  exact Finset.notMem_empty j hj
