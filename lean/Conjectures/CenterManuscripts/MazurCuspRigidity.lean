import Mathlib

theorem MCRAux.main (p : ℕ) [Fact (Nat.Prime p)] (R S : Type) [CommRing R] [IsLocalRing R]
    [CommRing S] (f : S →+* R)
    (hs : ∀ r : R, ∃ s : S, r - f s ∈ (IsLocalRing.maximalIdeal R) ^ 2)
    (u v : R →+* PadicInt p)
    (hm : ∀ r ∈ IsLocalRing.maximalIdeal R, (p : PadicInt p) ∣ u r ∧ (p : PadicInt p) ∣ v r)
    (hc : u.comp f = v.comp f) : u = v := by
  have key : ∀ n : ℕ, ∀ r : R, (p : PadicInt p) ^ n ∣ u r - v r := by
    intro n
    induction n with
    | zero => intro r; simp
    | succ n ih =>
      intro r
      obtain ⟨s, hsr⟩ := hs r
      have h1 : ∀ x ∈ (IsLocalRing.maximalIdeal R) ^ 2, (p : PadicInt p) ^ (n + 1) ∣ u x - v x := by
        intro x hx
        rw [pow_two] at hx
        refine Submodule.mul_induction_on hx ?_ ?_
        · intro a ha b hb
          have e : u (a * b) - v (a * b) = (u b - v b) * u a + (u a - v a) * v b := by
            rw [map_mul, map_mul]; ring
          rw [e, pow_succ]
          exact dvd_add (mul_dvd_mul (ih b) (hm a ha).1) (mul_dvd_mul (ih a) (hm b hb).2)
        · intro x y hx hy
          rw [map_add, map_add, add_sub_add_comm]
          exact dvd_add hx hy
      have h2 : u (f s) = v (f s) := RingHom.congr_fun hc s
      have e : u r - v r = u (r - f s) - v (r - f s) := by
        rw [map_sub, map_sub, h2]; ring
      rw [e]
      exact h1 _ hsr
  refine RingHom.ext fun r => ?_
  rw [← sub_eq_zero]
  by_contra hx
  have h := (PadicInt.mem_span_pow_iff_le_valuation (u r - v r) hx
    ((u r - v r).valuation + 1)).1 (Ideal.mem_span_singleton.2 (key _ r))
  omega

theorem Conjectures.CenterManuscripts.MazurCuspRigidity : (by
  classical
  exact ∀ (p : ℕ) [Fact (Nat.Prime p)], 2 < p → let A := PadicInt p; ∀ (R S : Type) [CommRing R] [IsLocalRing R] [CommRing S] (f : S →+* R), let m := IsLocalRing.maximalIdeal R; (∀ r : R, ∃ s : S, r - f s ∈ m^2) → ∀ u v : R →+* A, (∀ r ∈ m, (p:A) ∣ u r ∧ (p:A) ∣ v r) → u.comp f = v.comp f → u = v) := by
  intro p _ _ A R S _ _ _ f m hs u v hm hc
  exact MCRAux.main p R S f hs u v hm hc
