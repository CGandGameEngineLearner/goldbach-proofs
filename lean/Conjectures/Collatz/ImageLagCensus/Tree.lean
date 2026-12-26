import Conjectures.Collatz.ImageLagCensus.Base

namespace CollatzCensus

/-- The six possible exponents realize both nonzero predecessor classes. -/
private theorem exponents {y : ℕ} (hu : y % 3 ≠ 0) :
    ∃ a b : Fin 6, 2^(a.val + 1) * y % 9 = 4 ∧ 2^(b.val + 1) * y % 9 = 7 := by
  have table : ∀ r : Fin 9, r.val % 3 ≠ 0 →
      (∃ a : Fin 6, 2^(a.val + 1) * r.val % 9 = 4) ∧
      (∃ b : Fin 6, 2^(b.val + 1) * r.val % 9 = 7) := by decide
  have mod9 (c : ℕ) : c * y % 9 = c * (y % 9) % 9 := by
    rw [Nat.mul_mod c y 9, Nat.mul_mod c (y % 9) 9, Nat.mod_mod]
  obtain ⟨⟨a, ha⟩, b, hb⟩ := table ⟨y % 9, by omega⟩ (by change y % 9 % 3 ≠ 0; omega)
  exact ⟨a, b, (mod9 _).trans ha, (mod9 _).trans hb⟩

private theorem drop_twos (n y : ℕ) : V n (2^n * y) = y := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Nat.mul_assoc, v_add]
    have h (x : ℕ) : V 1 (2*x) = x := by simp [v_succ, T]
    rw [h, ih]

private def branch (x y : ℕ) : Prop :=
  x % 2 = 1 ∧ x % 3 ≠ 0 ∧ x ≤ 22 * y ∧
    ∃ i ≤ 6, 3*x + 1 = 2^i * y ∧ V i x = y

private theorem predecessor {y r : ℕ} (a : Fin 6)
    (hr : r = 4 ∨ r = 7) (h : 2^(a.val + 1) * y % 9 = r) :
    ∃ x : ℕ, branch x y ∧ (3*x + 1) % 9 = r := by
  let x := (2^(a.val + 1) * y - 1) / 3
  have ev : 2^(a.val + 1) * y = 2 * (2^a.val * y) := by
    rw [pow_succ', Nat.mul_assoc]
  have e : 3*x + 1 = 2^(a.val + 1) * y := by dsimp [x]; omega
  have odd : x % 2 = 1 := by omega
  have unit : x % 3 ≠ 0 := by omega
  have small : x ≤ 22 * y := by
    have hpow : 2^(a.val + 1) ≤ (64 : ℕ) := Nat.pow_le_pow_right (by decide) (show a.val + 1 ≤ 6 by omega)
    have := Nat.mul_le_mul_right y hpow
    omega
  refine ⟨x, ⟨odd, unit, small, a.val + 1, by omega, e, ?_⟩, by rw [e, h]⟩
  have step : V 1 x = 2^a.val * y := by
    change T x = _
    rw [T, ite_eq_right (by omega), e, ev]
    omega
  rw [v_add, step, drop_twos]

private theorem pair {y : ℕ} (hu : y % 3 ≠ 0) :
    ∃ S : Finset ℕ, S.card = 2 ∧ ∀ x ∈ S, branch x y := by
  obtain ⟨a,b,ha,hb⟩ := exponents hu
  obtain ⟨u,hu,ru⟩ := predecessor a (Or.inl rfl) ha
  obtain ⟨v,hv,rv⟩ := predecessor b (Or.inr rfl) hb
  have ne : u ≠ v := by intro eq; subst v; omega
  refine ⟨{u,v}, by simp [ne], ?_⟩
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with rfl | rfl
  · exact hu
  · exact hv

private theorem odd_part_le {u v a b : ℕ} (hu : u % 2 = 1)
    (le : a ≤ b) (eq : 2^a * u = 2^b * v) : u = v := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le le
  rw [pow_add, Nat.mul_assoc] at eq
  have h := Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (2 : ℕ)^a) eq
  cases k with
  | zero => simpa using h
  | succ k => rw [pow_succ', Nat.mul_assoc] at h; omega

/-- Distinct odd parents cannot have a common predecessor. -/
private theorem parent_unique {x u v : ℕ} (hu : u % 2 = 1) (hv : v % 2 = 1)
    (a : branch x u) (b : branch x v) : u = v := by
  obtain ⟨i, _, hi, _⟩ := a.2.2.2
  obtain ⟨j, _, hj, _⟩ := b.2.2.2
  rcases le_total i j with h | h
  · exact odd_part_le hu h (hi.symm.trans hj)
  · exact (odd_part_le hv h (hj.symm.trans hi)).symm

theorem many_starts {y : ℕ} (hy : y % 2 = 1) (hu : y % 3 ≠ 0) (k : ℕ) :
    ∃ S : Finset ℕ, S.card = 2^k ∧ ∀ z ∈ S, z % 2 = 1 ∧ z % 3 ≠ 0 ∧
      z ≤ 22^k * y ∧ ∃ i ≤ 6*k, V i z = y := by
  induction k with
  | zero =>
    refine ⟨{y}, by simp, ?_⟩
    intro z hz
    obtain rfl := Finset.mem_singleton.mp hz
    exact ⟨hy, hu, by simp, 0, by simp, rfl⟩
  | succ k ih =>
    obtain ⟨S, size, valid⟩ := ih
    have two (z : ℕ) (hz : z ∈ S) := pair (valid z hz).2.1
    choose! F card next using two
    refine ⟨S.biUnion F, ?_, ?_⟩
    · have disj : Set.PairwiseDisjoint (↑S : Set ℕ) F := by
        intro u hu v hv ne
        exact Finset.disjoint_left.mpr fun x hx hx' => ne
          (parent_unique (valid u hu).1 (valid v hv).1 (next u hu x hx) (next v hv x hx'))
      rw [Finset.card_biUnion disj, Finset.sum_congr rfl card]
      simp [size, pow_succ]
    · intro x hx
      obtain ⟨z, hz, hxz⟩ := Finset.mem_biUnion.mp hx
      obtain ⟨_, _, sz, i, ti, hi⟩ := valid z hz
      obtain ⟨ox, ux, sx, j, tj, _, hj⟩ := next z hz x hxz
      refine ⟨ox, ux, ?_, i + j, by omega, by rw [v_add, hj, hi]⟩
      rw [pow_succ', Nat.mul_assoc]
      exact sx.trans (Nat.mul_le_mul_left 22 sz)

end CollatzCensus
