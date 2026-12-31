import Mathlib

theorem Conjectures.LanglandsBridges.BridgeV1CartanIwasawaLeadingCells : (by
  classical
  exact
    ∀ (M Λ D F I : Type) [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
      [CommGroup Λ] [Field F] [Fintype I]
      (K R : Subgroup M) (b : M → R) (l : R →* Λ) (t : D → R)
      (ht : D → ℕ) (w : I → Λ →* Multiplicative ℤ)
      (ν : F → ℤ) (n : I → ℕ) (ρ : ∀ i, M →* Matrix (Fin (n i)) (Fin (n i)) F),
    IsCompact (K : Set M) → IsOpen (K : Set M) →
    (∀ x, (b x).val⁻¹ * x ∈ K) →
    (∀ x : R, x.val ∈ K → l x = 1) →
    (∀ x : M, ∃! d, ∃ a ∈ K, ∃ c ∈ K, x = a * (t d).val * c) →
    (∀ x y, x ≠ 0 → y ≠ 0 → ν (x*y) = ν x + ν y) →
    (∀ x y, x ≠ 0 → y ≠ 0 → x+y ≠ 0 → min (ν x) (ν y) ≤ ν (x+y)) →
    let W := fun i a => Multiplicative.toAdd (w i a)
    let lead := fun d => l (t d)
    let wt := fun x : M ⧸ K => l (b x.out)
    (∀ i k, k ∈ K → ∀ a c, ρ i k a c ≠ 0 → 0 ≤ ν (ρ i k a c)) →
    (∀ i d a c, ρ i (t d).val a c ≠ 0 → -W i (lead d) ≤ ν (ρ i (t d).val a c)) →
    (∀ i (r : R), ∃ a c, ρ i r.val a c ≠ 0 ∧ ν (ρ i r.val a c) = -W i (l r)) →
    (∀ d e, (∀ i, W i (lead d) ≤ W i (lead e)) → d = e ∨ ht d < ht e) →
    ∃ cell : D → Finset (M ⧸ K),
      (∀ x, ∃! d, x ∈ cell d) ∧
      (∀ d x y, x ∈ cell d → (y ∈ cell d ↔ ∃ k ∈ K, k • x = y)) ∧
      (∀ d, ∃ x ∈ cell d, wt x = lead d) ∧
      (∀ d e, ht e ≤ ht d → e ≠ d → ∀ x ∈ cell e, wt x ≠ lead d) ∧
      (∀ d x, x ∈ cell d ↔ ∃ k ∈ K, k • (↑(t d).val : M ⧸ K) = x) ∧
      (∀ d x, x ∈ cell d → ∀ i, W i (wt x) ≤ W i (lead d))) := by
  classical
  intro M Λ D F I _ _ _ _ _ _ K R b l t ht w ν n ρ hc ho hb hl hd vm va W lead wt hk ht' hr hh
  have vs (J : Type) (f : J → F) (z : ℤ) (hf : ∀ j, f j ≠ 0 → z ≤ ν (f j))
      (s : Finset J) : (∑ j ∈ s, f j) ≠ 0 → z ≤ ν (∑ j ∈ s, f j) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert j s hj ih =>
      rw [Finset.sum_insert hj]
      by_cases h : f j = 0
      · rw [h, zero_add]; exact ih
      by_cases g : ∑ k ∈ s, f k = 0
      · rw [g, add_zero]; exact hf j
      intro hne
      exact (le_min (hf j h) (ih g)).trans (va _ _ h g hne)
  let B := fun (i : I) (x : M) (z : ℤ) => ∀ a c, ρ i x a c ≠ 0 → z ≤ ν (ρ i x a c)
  have bm (i : I) (x y : M) (u v : ℤ) (hx : B i x u) (hy : B i y v) :
      B i (x*y) (u+v) := by
    intro a c
    rw [map_mul, Matrix.mul_apply]
    refine vs _ (fun j => ρ i x a j * ρ i y j c) _ ?_ Finset.univ
    intro j hn
    obtain ⟨h₁,h₂⟩ := mul_ne_zero_iff.mp hn
    rw [vm _ _ h₁ h₂]
    exact add_le_add (hx a j h₁) (hy j c h₂)
  let q := fun d => (↑(t d).val : M ⧸ K)
  let orb := fun d => (fun k : M => k • q d) '' (K : Set M)
  have fin (d : D) : (orb d).Finite := by
    let U := fun a : K => {k : M | (a.val * (t d).val)⁻¹ * (k * (t d).val) ∈ K}
    have op (a : K) : IsOpen (U a) :=
      ho.preimage (show Continuous (fun k : M => (a.val * (t d).val)⁻¹ * (k * (t d).val)) by fun_prop)
    have cov : (K : Set M) ⊆ ⋃ a : K, U a := by
      intro k h
      exact Set.mem_iUnion.mpr ⟨⟨k,h⟩, by simp [U]⟩
    obtain ⟨s,hs⟩ := hc.elim_finite_subcover U op cov
    refine (s.finite_toSet.image (fun a : K => a.val • q d)).subset ?_
    rintro _ ⟨k,hk',rfl⟩
    obtain ⟨a,ha⟩ := Set.mem_iUnion.mp (hs hk')
    obtain ⟨has,ha'⟩ := Set.mem_iUnion.mp ha
    exact ⟨a,has, QuotientGroup.eq.mpr ha'⟩
  let cell := fun d => (fin d).toFinset
  have mem (d : D) (x : M ⧸ K) : x ∈ cell d ↔ ∃ k ∈ K, k • q d = x := by
    exact Set.Finite.mem_toFinset (fin d)
  have dc (d : D) (g : M) : (↑g : M ⧸ K) ∈ cell d ↔
      ∃ a ∈ K, ∃ c ∈ K, g = a * (t d).val * c := by
    rw [mem]
    constructor
    · rintro ⟨a,ha,h⟩
      change (↑(a * (t d).val) : M ⧸ K) = ↑g at h
      exact ⟨a,ha,_,QuotientGroup.eq.mp h,(mul_inv_cancel_left _ _).symm⟩
    · rintro ⟨a,ha,c,hc',rfl⟩
      refine ⟨a,ha,?_⟩
      change (↑(a * (t d).val) : M ⧸ K) = ↑(a * (t d).val * c)
      exact QuotientGroup.eq.mpr (by rw [inv_mul_cancel_left]; exact hc')
  have rep (x : M ⧸ K) : (↑(b x.out).val : M ⧸ K) = x :=
    (QuotientGroup.eq.mpr (hb x.out)).trans (Quotient.out_eq x)
  have bound (d : D) (x : M ⧸ K) (hx : x ∈ cell d) (i : I) : W i (wt x) ≤ W i (lead d) := by
    obtain ⟨a,ha,c,hc',he⟩ := (dc d (b x.out).val).mp (by rw [rep]; exact hx)
    have hB : B i (b x.out).val (-W i (lead d)) := by
      rw [he]
      simpa only [zero_add, add_zero] using bm i (a * (t d).val) c (0 + -W i (lead d)) 0
        (bm i a (t d).val 0 (-W i (lead d)) (hk i a ha) (ht' i d)) (hk i c hc')
    obtain ⟨j,k,hne,hv⟩ := hr i (b x.out)
    exact neg_le_neg_iff.mp ((hB j k hne).trans_eq hv)
  refine ⟨cell,?_,?_,?_,?_,mem,bound⟩
  · intro x
    rw [← rep x]
    simp only [dc]
    exact hd _
  · intro d x y hx
    obtain ⟨a,ha,rfl⟩ := (mem d x).mp hx
    rw [mem]
    constructor
    · rintro ⟨k,hk',rfl⟩
      exact ⟨k * a⁻¹,K.mul_mem hk' (K.inv_mem ha),by rw [← mul_smul, inv_mul_cancel_right]⟩
    · rintro ⟨k,hk',rfl⟩
      exact ⟨k*a,K.mul_mem hk' ha,mul_smul _ _ _⟩
  · intro d
    refine ⟨q d,(mem d _).mpr ⟨1,K.one_mem,one_smul _ _⟩,?_⟩
    have h := hl ((b (q d).out)⁻¹ * t d) (QuotientGroup.eq.mp (rep (q d)))
    rw [map_mul,map_inv,inv_mul_eq_one] at h
    exact h
  · intro d e he hne x hx hw
    have h := hh d e (fun i => by rw [← hw]; exact bound e x hx i)
    exact h.elim (fun h' => hne h'.symm) (not_lt_of_ge he)
