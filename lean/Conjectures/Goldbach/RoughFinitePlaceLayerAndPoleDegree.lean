import Mathlib

open Finset Polynomial

theorem Conjectures.Goldbach.RoughFinitePlaceLayerAndPoleDegree : (by
  classical
  exact
    (∀ (k : Type) [Field k] (A : Polynomial k) (S : Finset k) (E q N : ℕ),
      A ≠ 0 → A.natDegree ≤ E → (∀ x ∈ S, A.eval x = 0) → 1 ≤ q →
      S.card ≤ E ∧ q * (E + N) < 8 * q * (E + N + 1)) ∧
    ((∀ (ι : Type) (P : Finset ι) (vp : ι → ℕ × ℕ),
        (∑ pair ∈ P.image vp, (P.filter (fun p => vp p = pair)).card) = P.card) ∧
      (∀ (k : Type) [Field k] (H : Polynomial k) (Q : Finset (Polynomial k)),
        H ≠ 0 → (∀ g ∈ Q, g.Monic ∧ Irreducible g ∧ g ∣ H) →
        (∀ g₁ ∈ Q, ∀ g₂ ∈ Q, g₁ ≠ g₂ → ¬ Associated g₁ g₂) →
        (∑ g ∈ Q, g.natDegree) ≤ H.natDegree)) ∧
    (∀ (k : Type) [Field k] (F A B : Polynomial k) (q N D : ℕ),
      F ≠ 0 → A ≠ 0 → B ≠ 0 → 1 ≤ q →
      F.natDegree ≤ N → A.natDegree + B.natDegree ≤ 2 * D →
      (F * A * B).natDegree ≤ N + 2 * D ∧
      (F * A * B).natDegree < 10 * q ^ 2 * (N + D + 1)) ∧
    (∀ (R : Type) [CommRing R] (a b : R) (s : ℕ), IsCoprime a b → IsCoprime (a ^ s) (b ^ s))) := by
  classical
  refine ⟨?_,⟨?_,?_⟩,?_,?_⟩
  · intro k _ A S E q N hA bd h hq
    refine ⟨(card_le_degree_of_subset_roots ?_).trans bd,?_⟩
    · exact fun x hx => (mem_roots hA).mpr (h x hx)
    · nlinarith
  · intro ι P v
    exact (card_eq_sum_card_fiberwise (f := v) (s := P) (t := P.image v)
      (fun i hi => mem_image_of_mem v hi)).symm
  · intro k _ H Q hn hg dis
    rw [← natDegree_prod Q (fun g => g) (fun g h => (hg g h).2.1.ne_zero)]
    refine natDegree_le_of_dvd (prod_dvd_of_coprime ?_ (fun g h => (hg g h).2.2)) hn
    intro a ha b hb ne
    have x := (hg a ha).2.1
    exact x.coprime_iff_not_dvd.mpr (fun e => dis a ha b hb ne
      (x.associated_of_dvd (hg b hb).2.1 e))
  · intro k _ F A B q N D hf ha hb hq f h
    rw [natDegree_mul (mul_ne_zero hf ha) hb, natDegree_mul hf ha]
    have t := Nat.mul_le_mul_right (N+D+1) (show 10 ≤ 10*q^2 by nlinarith)
    omega
  · exact fun R _ a b s h => h.pow
