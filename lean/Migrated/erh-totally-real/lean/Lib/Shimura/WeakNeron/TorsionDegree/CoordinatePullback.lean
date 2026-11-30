import Lib.Shimura.WeakNeron.TorsionDegree.DegreeBound

/-! # Pullback by rational functions of bounded coordinate degree

A common denominator clears the pullback of every polynomial of degree at most
`t` using its `t`-th power. The resulting functions have degree at most `q*t`.
-/

noncomputable section

open MvPolynomial

namespace New.WeakNeron.TorsionDegree

variable {k L : Type} [Field k] [Field L] [Algebra k L] {m : ℕ}

/-- Functions representable by a polynomial of total degree at most `t`. -/
abbrev coordinateSpace (k : Type) [Field k] {A : Type} [CommRing A] [Algebra k A] {m : ℕ}
    (r : Fin m → A) (t : ℕ) : Submodule k A :=
  (restrictTotalDegree (Fin m) k t).map (aeval r).toLinearMap

variable {r : Fin m → L} {x y : L} {s t : ℕ}

theorem one_mem_coordinateSpace (r : Fin m → L) (t : ℕ) : (1 : L) ∈ coordinateSpace k r t :=
  ⟨1, (mem_restrictTotalDegree _ _ _).2 (by simp), map_one (aeval r : MvPolynomial _ k →ₐ[k] L)⟩

theorem mul_mem_coordinateSpace (hx : x ∈ coordinateSpace k r s) (hy : y ∈ coordinateSpace k r t) :
    x * y ∈ coordinateSpace k r (s+t) := by
  obtain ⟨P,hP,rfl⟩ := hx
  obtain ⟨Q,hQ,rfl⟩ := hy
  exact ⟨P*Q, (mem_restrictTotalDegree _ _ _).2 ((totalDegree_mul _ _).trans
    (Nat.add_le_add ((mem_restrictTotalDegree _ _ _).1 hP) ((mem_restrictTotalDegree _ _ _).1 hQ))),
    map_mul (aeval r) _ _⟩

theorem pow_mem_coordinateSpace (hx : x ∈ coordinateSpace k r s) (n : ℕ) :
    x ^ n ∈ coordinateSpace k r (s*n) := by
  induction n with
  | zero => simpa using one_mem_coordinateSpace (k := k) r 0
  | succ n ih => simpa [pow_succ,Nat.mul_succ] using mul_mem_coordinateSpace ih hx

private theorem prod_mem_coordinateSpace {ι : Type} (I : Finset ι) (z : ι → L) (d : ι → ℕ)
    (hz : ∀ i ∈ I, z i ∈ coordinateSpace k r (d i)) :
    ∏ i ∈ I, z i ∈ coordinateSpace k r (∑ i ∈ I, d i) := by
  classical
  induction I using Finset.induction_on with
  | empty => simpa using one_mem_coordinateSpace (k := k) r 0
  | insert i I hi ih =>
    rw [Finset.prod_insert hi,Finset.sum_insert hi]
    exact mul_mem_coordinateSpace (hz i (Finset.mem_insert_self _ _))
      (ih fun j hj ↦ hz j (Finset.mem_insert_of_mem hj))

/-- Pullback along a rational map whose coordinates share a denominator of degree `q`. -/
theorem cleared_pullback_mem (e : L →ₐ[k] L) {H : L} {q : ℕ}
    (hH : H ∈ coordinateSpace k r q)
    (hr : ∀ i, H * e (r i) ∈ coordinateSpace k r q)
    (hx : x ∈ coordinateSpace k r t) : H ^ t * e x ∈ coordinateSpace k r (q*t) := by
  classical
  obtain ⟨P,hP,rfl⟩ := hx
  have ht := (mem_restrictTotalDegree _ _ _).1 hP
  change H ^ t * e (aeval r P) ∈ _
  nth_rw 1 [P.as_sum]
  rw [map_sum,map_sum,Finset.mul_sum]
  apply Submodule.sum_mem
  intro a ha
  let δ := ∑ i ∈ a.support, a i
  have he : δ ≤ t := (le_totalDegree ha).trans ht
  have hp := prod_mem_coordinateSpace (k := k) a.support (fun i ↦ (H * e (r i)) ^ a i)
    (fun i ↦ q*a i) fun i _ ↦ pow_mem_coordinateSpace (hr i) (a i)
  rw [← Finset.mul_sum] at hp
  have hm := mul_mem_coordinateSpace (pow_mem_coordinateSpace hH (t-δ)) hp
  have d : q*(t-δ) + q*δ = q*t := by rw [← Nat.mul_add, Nat.sub_add_cancel he]
  change _ ∈ coordinateSpace k r (q*(t-δ)+q*δ) at hm
  rw [d] at hm
  have hv : H^(t-δ) * (∏ i ∈ a.support, (H * e (r i)) ^ a i) =
      H^t * (∏ i ∈ a.support, e (r i) ^ a i) := by
    simp only [mul_pow,Finset.prod_mul_distrib,Finset.prod_pow_eq_pow_sum,← mul_assoc]
    rw [← pow_add, Nat.sub_add_cancel he]
  rw [hv] at hm
  rw [aeval_monomial, map_mul, e.commutes, Finsupp.prod, map_prod]
  simp only [map_pow]
  rw [mul_left_comm, ← Algebra.smul_def]
  exact Submodule.smul_mem _ _ hm

end New.WeakNeron.TorsionDegree
