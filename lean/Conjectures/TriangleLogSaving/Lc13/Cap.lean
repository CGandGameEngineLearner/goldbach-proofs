import Conjectures.TriangleLogSaving.Lc13.Defs

namespace LeafD
open Finset

theorem cap (N : ℕ) : ∀ X ∈ B N, X ⊆ Finset.Icc 2 (D N) ∧ X.card ≤ 2 := by
  intro X hX
  obtain ⟨x,hx,hy⟩ := mem_biUnion.mp hX
  obtain ⟨y,_,he⟩ := mem_image.mp hy
  have h : ∀ p ∈ X, p ∈ Icc 2 (D N) ∧ p.Prime ∧ p ∣ x := by
    intro p hp
    rw [← he] at hp
    exact mem_filter.mp (mem_inter.mp hp).1
  refine ⟨fun p hp => (h p hp).1, ?_⟩
  obtain ⟨hx',_,_,_,hc,_⟩ := mem_filter.mp hx
  obtain ⟨hx₁,hx₂⟩ := mem_Icc.mp hx'
  by_contra! hcard
  have hd : (∏ p ∈ X, p) ∣ x := prod_primes_dvd x
    (fun p hp => (h p hp).2.1.prime) (fun p hp => (h p hp).2.2)
  apply (not_le_of_gt hc)
  calc
    x.minFac^3 ≤ x.minFac^X.card := Nat.pow_le_pow_right (Nat.minFac_pos x) hcard
    _ = ∏ _p ∈ X, x.minFac := by rw [prod_const]
    _ ≤ ∏ p ∈ X, p := prod_le_prod fun p hp =>
      Nat.minFac_le_of_dvd (mem_Icc.mp (h p hp).1).1 (h p hp).2.2
    _ ≤ x := Nat.le_of_dvd hx₁ hd
    _ ≤ N := hx₂

end LeafD
