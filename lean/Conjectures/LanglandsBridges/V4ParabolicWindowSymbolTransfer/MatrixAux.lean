import Mathlib
namespace PWS

private theorem powV {R : Type} [Field R] (ν : R → ℤ)
    (hm : ∀ x y, x ≠ 0 → y ≠ 0 → ν (x*y) = ν x + ν y)
    (π : R) (hπ : π ≠ 0) (n : ℕ) : ν (π ^ n) = (n : ℤ) * ν π := by
  induction n with
  | zero =>
    have h := hm 1 1 one_ne_zero one_ne_zero
    simp at h
    simp [h]
  | succ n ih =>
    rw [pow_succ, hm _ _ (pow_ne_zero _ hπ) hπ, ih]
    push_cast
    ring


set_option maxHeartbeats 400000 in
theorem separate {A V : Type} [Group A] (Δ D P : Subgroup A) (z : P)
    (n : ℕ) (o : Fin n) (v₀ : V) (K : V → Type) [∀ v, Field (K v)]
    (ν : ∀ v, K v → ℤ) (ρ : ∀ v, A →* Matrix (Fin n) (Fin n) (K v))
    (b : Fin n → K v₀) :
    (∀ v x y, x ≠ 0 → y ≠ 0 → ν v (x*y) = ν v x + ν v y) →
    (∀ γ∈Δ, γ ∉ P → ∃ i : Fin n, i ≠ o ∧
      (∀ v, ρ v γ i o ≠ 0) ∧ ∃ E : Finset V, ∀ T : Finset V, E ⊆ T →
        (∑ v∈T, ν v (ρ v γ i o)) = 0) →
    (∀ x y : P, ∃ B : V →₀ ℕ, ∀ d∈D, ∀ v i,
      let a := ρ v (x.val*d*y.val⁻¹) i o
      a ≠ 0 → -(B v : ℤ) ≤ ν v a) →
    (∀ v, v ≠ v₀ → ρ v z.val = 1) →
    ρ v₀ z.val = Matrix.diagonal b → (∀ i, b i ≠ 0) →
    (∀ i, i ≠ o → ν v₀ (b o) < ν v₀ (b i)) →
    ∀ T : Finset P, ∃ N : ℕ, ∀ m ≥ N, ∀ x∈T, ∀ y∈T,
      ∀ γ∈Δ, ∀ d∈D, (z^m*x).val = γ*(z^m*y).val*d → γ∈P := by
  classical
  intro hm hprod hbound haway hdiag hne hgap T
  choose B hB using hbound
  let cost (x y : P) := ∑ v∈(B x y).support, B x y v
  refine ⟨(∑ x∈T, ∑ y∈T, cost x y)+1,?_⟩
  intro m hm₀ x hx y hy γ hγ d hd eq
  have hcost : cost x y < m := by
    have h₁ := Finset.single_le_sum (f := cost x) (fun i _ => Nat.zero_le _) hy
    have h₂ := Finset.single_le_sum (f := fun a => ∑ j∈T, cost a j)
      (fun i _ => Nat.zero_le _) hx
    exact lt_of_le_of_lt (h₁.trans h₂) (show _ < m from hm₀)
  by_contra hnot
  obtain ⟨i,hi,hn,E,hE⟩ := hprod γ hγ hnot
  let u := x.val*d⁻¹*y.val⁻¹
  have eq' : γ*z.val^m = z.val^m*u := by
    simp only [Subgroup.coe_mul,Subgroup.coe_pow] at eq
    unfold u
    rw [← mul_assoc (z.val^m),← mul_assoc (z.val^m),eq]
    group
  have em (v : V) :
      ρ v γ * (ρ v z.val)^m = (ρ v z.val)^m * ρ v u := by
    rw [← map_pow, ← map_mul, ← map_mul,eq']
  have lb (v : V) (h : ρ v u i o ≠ 0) : -(B x y v : ℤ) ≤ ν v (ρ v u i o) :=
    hB x y d⁻¹ (D.inv_mem hd) v i h
  let L := insert v₀ (E ∪ (B x y).support)
  have hv : v₀ ∈ L := by simp [L]
  have bl : (B x y).support ⊆ L := fun v h => Finset.mem_insert_of_mem (Finset.mem_union_right _ h)
  have hval (v : V) :
      (if v = v₀ then (m : ℤ) else 0) ≤ ν v (ρ v γ i o) + (B x y v : ℤ) := by
    split
    · subst v
      have e := em v₀
      rw [hdiag,Matrix.diagonal_pow] at e
      have he := congrArg (fun M => M i o) e
      simp only [Matrix.mul_diagonal,Matrix.diagonal_mul,Pi.pow_apply] at he
      have hu : ρ v₀ u i o ≠ 0 := by
        intro hz
        rw [hz,mul_zero] at he
        exact (mul_ne_zero (hn _) (pow_ne_zero _ (hne _))) he
      have eqv := congrArg (ν v₀) he
      rw [hm _ _ _ (hn _) (pow_ne_zero _ (hne _)),hm _ _ _ (pow_ne_zero _ (hne _)) hu,
        powV _ (hm _) _ (hne _),powV _ (hm _) _ (hne _)] at eqv
      have gap := mul_le_mul_of_nonneg_left (show ν v₀ (b o) + 1 ≤ ν v₀ (b i) by
        have := hgap i hi; omega) (Int.natCast_nonneg m)
      rw [mul_add,mul_one] at gap
      have := lb _ hu
      omega
    · next hv' =>
      have e := em v
      rw [haway _ hv',one_pow,mul_one,one_mul] at e
      have hu := hn v
      rw [e] at hu ⊢
      have := lb _ hu
      omega
  have sum := Finset.sum_le_sum (s := L) (fun v _ => hval v)
  have tot := hE L (fun v h => Finset.mem_insert_of_mem (Finset.mem_union_left _ h))
  have ec : (∑ v∈L, B x y v) = cost x y := by
    symm
    exact Finset.sum_subset bl fun v _ hv' => by simpa using hv'
  rw [Finset.sum_add_distrib,tot,zero_add,← Nat.cast_sum,ec] at sum
  simp only [Finset.sum_ite_eq',if_pos hv] at sum
  omega
end PWS