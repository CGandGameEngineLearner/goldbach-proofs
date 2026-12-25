import Mathlib

namespace COSAux

open Fin.CommRing in
theorem iter_apply (q : ℕ) [NeZero q] (r : ℕ) (a : Fin q → ℤ) (j : Fin q) :
    ((fun (b : Fin q → ℤ) (i : Fin q) => b (i - 1))^[r]) a j = a (j - (r : Fin q)) := by
  induction r generalizing a j with
  | zero => simp
  | succ r ih =>
    simp only [Function.iterate_succ_apply']
    rw [ih]
    congr 1
    push_cast
    ring

open Fin.CommRing in
theorem orbit_sum (q : ℕ) [NeZero q] (a : Fin q → ℤ) (ha : ∑ j : Fin q, a j = 0) (j : Fin q) :
    ∑ r ∈ Finset.range q, ((fun (b : Fin q → ℤ) (i : Fin q) => b (i - 1))^[r]) a j = 0 := by
  simp only [iter_apply]
  rw [Finset.sum_range (fun r => a (j - (r : Fin q)))]
  have h : ∀ i : Fin q, ((i : ℕ) : Fin q) = i := fun i => by
    ext
    simp
  simp only [h]
  exact (Equiv.sum_comp (Equiv.subLeft j) a).trans ha

open Fin.CommRing in
theorem const_of_shift (q : ℕ) [NeZero q] (a : Fin q → ℤ)
    (hconst : ∀ j : Fin q, a j = a (j - 1)) : ∀ j : Fin q, a j = a 0 := by
  have hnat : ∀ n : ℕ, a (n : Fin q) = a 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [hconst ((n + 1 : ℕ) : Fin q), Nat.cast_succ, add_sub_cancel_right, ih]
  intro j
  have h : ((j : ℕ) : Fin q) = j := by
    ext
    simp
  have := hnat j.val
  rwa [h] at this

end COSAux

theorem Conjectures.Goldbach.RoughCyclotomicOrbitSumAndLatticeInj : (by
  classical
  exact
    (∀ (q : ℕ) [NeZero q],
      let σ : (Fin q → ℤ) → (Fin q → ℤ) := fun a j => a (j - 1);
      (∀ a : Fin q → ℤ, (∑ j : Fin q, a j) = 0 →
        ∀ j : Fin q, (∑ r ∈ Finset.range q, (σ^[r]) a j) = 0) ∧
      (∀ a : Fin q → ℤ, (∑ j : Fin q, a j) = 0 → a - σ a = 0 → a = 0)) ∧
    (∀ (J Λ : Type) [AddCommGroup J] [AddCommGroup Λ]
      (lamJ : J →+ J) (lamL : Λ →+ Λ) (cl : Λ →+ J) (m : ℕ)
      (d : Fin (m + 1) → J) (W : Fin (m + 1) → Λ),
      1 ≤ m → Function.Injective lamL → Function.Injective cl →
      (∀ x : Λ, lamJ (cl x) = cl (lamL x)) →
      lamJ (d 0) = cl (W 0) →
      (∀ t : Fin m, lamJ (d t.succ) = d t.castSucc) →
      (∀ t : Fin m, lamL (W t.succ) = W t.castSucc) →
      W ⟨m, Nat.lt_succ_self m⟩ ∉ Set.range lamL →
      d ⟨m, Nat.lt_succ_self m⟩ ∉ Set.range cl) ∧
    (∀ q : ℕ, 1 ≤ q →
      (∑ j ∈ Finset.range q, (1 : ℤ) ^ j) = (q : ℤ) ∧
      ∀ ζ : ℂ, ζ ^ q = 1 → ζ ≠ 1 → (∑ j ∈ Finset.range q, ζ ^ j) = 0)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q _
    intro σ
    refine ⟨?_, ?_⟩
    · intro a ha j
      exact COSAux.orbit_sum q a ha j
    · intro a ha h0
      have hconst : ∀ j : Fin q, a j = a (j - 1) := by
        intro j
        have := congrFun h0 j
        rw [Pi.sub_apply, Pi.zero_apply, sub_eq_zero] at this
        exact this
      have hall : ∀ j : Fin q, a j = a 0 := COSAux.const_of_shift q a hconst
      have hsum : (q : ℤ) * a 0 = 0 := by
        have : ∑ j : Fin q, a j = ∑ j : Fin q, a 0 := Finset.sum_congr rfl (fun j _ => hall j)
        rw [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at ha
        exact ha
      have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast NeZero.ne q
      have ha0 : a 0 = 0 := by
        rcases mul_eq_zero.mp hsum with h | h
        · exact absurd h hq0
        · exact h
      funext j
      simp [hall j, ha0]
  · intro J Λ _ _ lamJ lamL cl m d W hm hinjL hinjc hcomm h0 hd hW hWm
    rintro ⟨y, hy⟩
    have keyd : ∀ k (hk : k ≤ m), d ⟨m - k, by omega⟩ = cl (lamL^[k] y) := by
      intro k
      induction k with
      | zero => intro _; simpa using hy.symm
      | succ k ih =>
        intro hk
        have e1 : (Fin.succ (⟨m - (k + 1), by omega⟩ : Fin m)) =
            (⟨m - k, by omega⟩ : Fin (m + 1)) := by
          ext
          simp only [Fin.val_succ]
          omega
        have h1 : lamJ (d ⟨m - k, by omega⟩) = d ⟨m - (k + 1), by omega⟩ := by
          rw [← e1]
          exact hd _
        rw [← h1, ih (by omega), hcomm, Function.iterate_succ_apply']
    have keyW : ∀ k (hk : k ≤ m), W ⟨m - k, by omega⟩ = lamL^[k] (W ⟨m, Nat.lt_succ_self m⟩) := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have e1 : (Fin.succ (⟨m - (k + 1), by omega⟩ : Fin m)) =
            (⟨m - k, by omega⟩ : Fin (m + 1)) := by
          ext
          simp only [Fin.val_succ]
          omega
        have h1 : lamL (W ⟨m - k, by omega⟩) = W ⟨m - (k + 1), by omega⟩ := by
          rw [← e1]
          exact hW _
        rw [← h1, ih (by omega), Function.iterate_succ_apply']
    have hd0 := keyd m le_rfl
    have hW0 := keyW m le_rfl
    have e0 : (⟨m - m, by omega⟩ : Fin (m + 1)) = 0 := Fin.ext (by simp)
    rw [e0] at hd0 hW0
    rw [hd0, hcomm, hW0] at h0
    have h2 := hinjc h0
    rw [← Function.iterate_succ_apply' lamL m y, Function.iterate_succ_apply] at h2
    exact hWm ⟨y, hinjL.iterate m h2⟩
  · intro q hq
    refine ⟨by simp, ?_⟩
    intro ζ hζ hζ1
    rw [geom_sum_eq hζ1, hζ, sub_self, zero_div]
