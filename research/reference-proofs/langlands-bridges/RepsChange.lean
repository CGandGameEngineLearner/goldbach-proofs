import Mathlib

namespace V1Assembly

theorem repsChange {G : Type*} [Group G] (K : Subgroup G) (h : G)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V) (v : V)
    (hv : ∀ k ∈ K, π k v = v) {n m : ℕ} (p : Fin n → G) (q : Fin m → G)
    (hp : (∀ x, Iff (x ∈ DoubleCoset.doubleCoset h K K)
      (∃ j, (p j)⁻¹*x ∈ K)) ∧ (∀ j k, (p j)⁻¹*p k ∈ K → j = k))
    (hq : (∀ x, Iff (x ∈ DoubleCoset.doubleCoset h K K)
      (∃ j, (q j)⁻¹*x ∈ K)) ∧ (∀ j k, (q j)⁻¹*q k ∈ K → j = k)) :
    ∑ j, π (p j) v = ∑ j, π (q j) v := by
  have tr {x y z : G} (a : x⁻¹*y ∈ K) (b : y⁻¹*z ∈ K) : x⁻¹*z ∈ K := by
    simpa [mul_assoc] using K.mul_mem a b
  have pq (i : Fin n) : ∃ j, (q j)⁻¹*p i ∈ K :=
    (hq.1 _).mp ((hp.1 _).mpr ⟨i, by simp⟩)
  have qp (i : Fin m) : ∃ j, (p j)⁻¹*q i ∈ K :=
    (hp.1 _).mp ((hq.1 _).mpr ⟨i, by simp⟩)
  choose f hf using pq
  choose g hg using qp
  let e : Fin n ≃ Fin m :=
    ⟨f, g, fun i => hp.2 _ _ (tr (hg (f i)) (hf i)),
      fun i => hq.2 _ _ (tr (hf (g i)) (hg i))⟩
  refine Fintype.sum_equiv e _ _ ?_
  intro i
  have eq : π (q (f i) * ((q (f i))⁻¹*p i)) v = π (q (f i)) v := by
    rw [map_mul]
    change π (q (f i)) (π _ v) = _
    rw [hv _ (hf i)]
  rw [mul_inv_cancel_left] at eq
  exact eq

#print axioms repsChange
end V1Assembly
