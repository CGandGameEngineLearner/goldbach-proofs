import Conjectures.Collatz.ImageLagCensus.Base

namespace CollatzCensus

/-- Along any orbit segment the numerator has odd slope and a bounded constant term. -/
private theorem orbit_affine (n x : ℕ) :
    ∃ a b : ℕ, a % 2 = 1 ∧ b ≤ 4 ^ n ∧ 2 ^ n * V n x = a * x + b := by
  induction n with
  | zero => exact ⟨1, 0, by decide, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨a, b, ha, hb, he⟩ := ih
    rw [v_succ, T]
    split
    · refine ⟨a, b, ha, by rw [pow_succ]; omega, ?_⟩
      have h : 2 * (V n x / 2) = V n x := by omega
      rw [pow_succ, mul_assoc, h, he]
    · have hpow : 2 ^ n ≤ 4 ^ n := Nat.pow_le_pow_left (by decide) n
      refine ⟨3 * a, 3 * b + 2 ^ n, by omega, by rw [pow_succ]; omega, ?_⟩
      have h : 2 * ((3 * V n x + 1) / 2) = 3 * V n x + 1 := by omega
      rw [pow_succ, mul_assoc, h]
      calc
        _ = 3 * (2 ^ n * V n x) + 2 ^ n := by ring
        _ = _ := by rw [he]; ring

private theorem fixed_bound {D x : ℕ} (hD : 0 < D) (hx : 0 < x) (h : V D x = x) :
    x ≤ 4 ^ D := by
  obtain ⟨a, b, ha, hb, he⟩ := orbit_affine D x
  rw [h] at he
  have hl : a ≤ 2 ^ D :=
    Nat.le_of_mul_le_mul_right (show a * x ≤ 2 ^ D * x by omega) hx
  have hne : a ≠ 2 ^ D := by
    cases D with
    | zero => omega
    | succ d => rw [pow_succ]; omega
  have hmul := Nat.mul_le_mul_right x (show a + 1 ≤ 2 ^ D by omega)
  rw [add_mul, one_mul] at hmul
  omega

private theorem forward_unit {x : ℕ} (hx : x % 2 = 1) {p : ℕ} (hp : 0 < p) :
    V p x % 3 ≠ 0 := by
  induction p with
  | zero => omega
  | succ n ih =>
    rw [v_succ, T]
    cases n with
    | zero => rw [v_zero]; split <;> omega
    | succ n =>
      have h := ih (by omega)
      split <;> omega

private theorem odd_cycle {p D : ℕ} (hp : 0 < p) (x : ℕ)
    (hx : 0 < x) (hper : V p x = x) (hne : V D x ≠ x) :
    ∃ y : ℕ, y % 2 = 1 ∧ y % 3 ≠ 0 ∧ V p y = y ∧ V D y ≠ y := by
  induction x using Nat.strong_induction_on with
  | ind x ih =>
    by_cases h2 : x % 2 = 0
    · have ht : T x = x / 2 := ite_eq_left h2
      have hp' : V p (T x) = T x := by
        change V p (V 1 x) = V 1 x
        rw [← v_add, v_add', hper]
      have hback : V (p - 1) (T x) = x := by
        change V (p - 1) (V 1 x) = x
        rw [← v_add, Nat.sub_add_cancel hp, hper]
      refine ih (T x) (by omega) (by omega) hp' ?_
      intro he
      apply hne
      calc
        V D x = V D (V (p - 1) (T x)) := congrArg (V D) hback.symm
        _ = V (p - 1) (V D (T x)) := by rw [← v_add, v_add']
        _ = x := by rw [he, hback]
    · have ho : x % 2 = 1 := by omega
      have hu := forward_unit ho hp
      rw [hper] at hu
      exact ⟨x, ho, hu, hper, hne⟩

theorem bad_cycle (h : ¬ Bounded) {D : ℕ} (hD : 0 < D) :
    ∃ y p : ℕ, y % 2 = 1 ∧ y % 3 ≠ 0 ∧ 0 < p ∧ V p y = y ∧ V D y ≠ y := by
  by_contra hnone
  apply h
  refine ⟨4 ^ D, ?_⟩
  intro x p hx hp hper
  apply fixed_bound hD hx
  by_contra hne
  obtain ⟨y, ho, hu, hpy, hny⟩ := odd_cycle hp x hx hper hne
  exact hnone ⟨y, p, ho, hu, hp, hpy, hny⟩

end CollatzCensus
