import Mathlib

namespace V1Assembly

theorem localReps (G : Type) [Group G] (P K : Subgroup G) (h : G) (n : ℕ) (p : Fin n → G)
    (hp : (∀ x, Iff (x ∈ DoubleCoset.doubleCoset h K K) (∃ j, (p j)⁻¹*x ∈ K)) ∧
      (∀ j k, (p j)⁻¹*p k ∈ K → j = k))
    (hiw : ∀ x : G, ∃ y : G, y ∈ P ∧ y⁻¹*x ∈ K) :
    let f : G → ℂ := Set.indicator (DoubleCoset.doubleCoset h K K) (fun _ => (1 : ℂ))
    (∀ x, ∀ k ∈ K, f (k*x) = f x ∧ f (x*k) = f x) ∧
    (∃ S : Finset G, (∀ x ∈ S, ∀ y ∈ S, x⁻¹*y ∈ K → x = y) ∧
      (∀ x, f x ≠ 0 → ∃ y ∈ S, y⁻¹*x ∈ K)) ∧
    ∃ r : Fin n → ↥P, (∀ j, (r j).val⁻¹*p j ∈ K) ∧ (∀ j, f (r j).val ≠ 0) ∧
      (∀ j k, (r j).val⁻¹*(r k).val ∈ K → j = k) ∧
      ∀ x : ↥P, f x.val ≠ 0 → ∃ j, (r j).val⁻¹*x.val ∈ K := by
  classical
  intro f
  let cell := DoubleCoset.doubleCoset h K K
  have mul {x : G} (hx : x ∈ cell) {l r : G} (hl : l ∈ K) (hr : r ∈ K) :
      l*x*r ∈ cell := by
    obtain ⟨a, ha, b, hb, e⟩ := DoubleCoset.mem_doubleCoset.mp hx
    rw [e]
    exact DoubleCoset.mem_doubleCoset.mpr
      ⟨l*a, K.mul_mem hl ha, b*r, K.mul_mem hb hr, by simp [mul_assoc]⟩
  have abi (l r x : G) (hl : l ∈ K) (hr : r ∈ K) : f (l*x*r) = f x := by
    have he : l*x*r ∈ cell ↔ x ∈ cell :=
      ⟨fun hx => by simpa [mul_assoc] using mul hx (K.inv_mem hl) (K.inv_mem hr),
       fun hx => mul hx hl hr⟩
    change cell.indicator (fun _ => (1 : ℂ)) (l*x*r) = cell.indicator (fun _ => (1 : ℂ)) x
    simp [Set.indicator, he]
  have hne (x : G) : f x ≠ 0 ↔ x ∈ cell := by
    change cell.indicator (fun _ => (1 : ℂ)) x ≠ 0 ↔ x ∈ cell
    simp [Set.indicator]
  refine ⟨?_, ⟨Finset.univ.image p, ?_, ?_⟩, ?_⟩
  · intro x k hk
    exact ⟨by simpa using abi k 1 x hk K.one_mem, by simpa using abi 1 k x K.one_mem hk⟩
  · intro x hx y hy hxy
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hy
    exact congrArg p (hp.2 j k hxy)
  · intro x hx
    obtain ⟨j, hj⟩ := (hp.1 x).mp ((hne x).mp hx)
    exact ⟨p j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩, hj⟩
  have liftP : ∀ j, ∃ y : ↥P, y.val⁻¹*p j ∈ K := by
    intro j
    obtain ⟨y, hy, hk⟩ := hiw (p j)
    exact ⟨⟨y, hy⟩, hk⟩
  choose r hr using liftP
  have sym {x y : G} (hxy : x⁻¹*y ∈ K) : y⁻¹*x ∈ K := by simpa using K.inv_mem hxy
  have tr {x y z : G} (hxy : x⁻¹*y ∈ K) (hyz : y⁻¹*z ∈ K) : x⁻¹*z ∈ K := by
    simpa [mul_assoc] using K.mul_mem hxy hyz
  refine ⟨r, hr, ?_, ?_, ?_⟩
  · intro j
    exact (hne _).mpr ((hp.1 _).mpr ⟨j, sym (hr j)⟩)
  · intro j k hjk
    exact hp.2 j k (tr (sym (hr j)) (tr hjk (hr k)))
  · intro x hx
    obtain ⟨j, hj⟩ := (hp.1 _).mp ((hne _).mp hx)
    exact ⟨j, tr (hr j) hj⟩

#print axioms localReps

end V1Assembly
