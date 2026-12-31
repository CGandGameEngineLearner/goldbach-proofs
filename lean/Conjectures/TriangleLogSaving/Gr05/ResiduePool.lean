import Conjectures.TriangleLogSaving.Gr05.Model

open Finset Filter Real SiftGU
open scoped Classical Topology
noncomputable section
namespace Crown.ResPool

def proj (B : Finset ℕ) (p : ℕ) : Finset (ZMod p) := B.image fun (z : ℕ) => (z : ZMod p)

theorem boxBound (P B : Finset ℕ) (hp : ∀ p ∈ P, Nat.Prime p)
    (hb : B ⊆ range (∏ p ∈ P, p)) :
    (B.card:ℝ) ≤ ∏ p ∈ P, ((proj B p).card:ℝ) := by
  let a : P → ℕ := fun p => p.val
  have ha : Pairwise (fun i j => Nat.Coprime (a i) (a j)) := by
    intro i j hij
    exact (Nat.coprime_primes (hp _ i.property) (hp _ j.property)).mpr
      (fun h => hij (Subtype.ext h))
  have he : (∏ i, a i) = ∏ p ∈ P, p := prod_attach P id
  let f := fun z : ℕ => ZMod.prodEquivPi a ha (z : ZMod (∏ i, a i))
  have h (z : ℕ) (p : P) : f z p = (z : ZMod (a p)) := by
    unfold f
    rw [ZMod.prodEquivPi_apply,map_natCast]
  have hinj : Set.InjOn f ↑B := by
    intro x hx y hy eq
    have e := (ZMod.prodEquivPi a ha).injective eq
    rw [ZMod.natCast_eq_natCast_iff',he,Nat.mod_eq_of_lt (mem_range.mp (hb hx)),
      Nat.mod_eq_of_lt (mem_range.mp (hb hy))] at e
    exact e
  have hsub : B.image f ⊆ Fintype.piFinset (fun i => proj B (a i)) := by
    intro b hb'
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hb'
    apply Fintype.mem_piFinset.mpr
    intro p
    rw [h]
    exact mem_image.mpr ⟨z,hz,rfl⟩
  have count := card_le_card hsub
  rw [card_image_of_injOn hinj,Fintype.card_piFinset] at count
  have hc : B.card ≤ ∏ p ∈ P, (proj B p).card :=
    count.trans_eq (prod_attach P fun p => (proj B p).card)
  exact_mod_cast hc

theorem dense {A : ℝ} {Q : ℕ} (hq : 0 < Q) (S : Finset ℕ) (hs : 0 < S.card)
    (hu : ∀ r : ℕ, ((S.filter fun z => z % Q = r % Q).card:ℝ)*Q ≤ A*S.card) :
    ∃ B : Finset ℕ, B ⊆ range Q ∧ (Q:ℝ) ≤ 2*A*B.card ∧
      ∀ p : ℕ, p ∣ Q → ∀ r ∈ proj B p,
        1/(2*(Q:ℝ))*S.card ≤ ((S.filter fun (z : ℕ) => (z:ZMod p) = r).card:ℝ) := by
  let s := fun r : ℕ => S.filter fun z => z % Q = r % Q
  let D := 1/(2*(Q:ℝ))*S.card
  let B := (range Q).filter fun r => D ≤ (s r).card
  refine ⟨B,filter_subset _ _,?_,?_⟩
  · have tot : (∑ r ∈ range Q, ((s r).card:ℝ)*Q) = (S.card:ℝ)*Q := by
      rw [← sum_mul]
      congr 1
      have eq : (∑ r ∈ range Q, (s r).card) = S.card := by
        calc
          _ = ∑ r ∈ range Q, (S.filter fun z => z % Q = r).card := by
            exact sum_congr rfl fun r hr => by unfold s; rw [Nat.mod_eq_of_lt (mem_range.mp hr)]
          _ = _ := by
            simpa using (sum_fiberwise_of_maps_to (s := S) (t := range Q)
              (g := fun z => z % Q) (fun _ _ => mem_range.mpr (Nat.mod_lt _ hq))
              (fun _ => (1:ℕ)))
      exact_mod_cast eq
    have hh : (S.card:ℝ)*Q ≤ ∑ r ∈ range Q,
        ((if D ≤ (s r).card then A*S.card else 0) + (S.card:ℝ)/2) := by
      rw [← tot]
      refine sum_le_sum fun r _ => ?_
      split
      next => exact (hu r).trans (le_add_of_nonneg_right (by positivity))
      next h =>
        rw [zero_add]
        convert mul_le_mul_of_nonneg_right (le_of_not_ge h) (Nat.cast_nonneg (α := ℝ) Q) using 1
        unfold D
        field_simp
    rw [sum_add_distrib,← sum_filter,sum_const,sum_const,card_range,nsmul_eq_mul,nsmul_eq_mul] at hh
    apply le_of_mul_le_mul_left _ (show (0:ℝ)<S.card by positivity)
    unfold B
    linarith
  · intro p hd r hr
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hr
    refine ((mem_filter.mp hx).2).trans ?_
    apply Nat.cast_le.mpr
    apply card_le_card
    intro z hz
    obtain ⟨hz,he⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨hz,(ZMod.natCast_eq_natCast_iff _ _ _).mpr
      (Nat.ModEq.of_dvd hd he)⟩

end Crown.ResPool
