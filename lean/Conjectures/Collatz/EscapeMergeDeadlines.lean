import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Logic.Function.Iterate
import Mathlib.Algebra.BigOperators.Ring.Finset

theorem Conjectures.Collatz.EscapeMergeDeadlines : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let S : ℕ → ℕ → Prop := fun x n => ∀ i j : ℕ, i < j → j ≤ n → T^[i] x ≠ T^[j] x; let W : ℕ → ℕ → ℕ := fun x n => ((Finset.range n).filter (fun i => T^[i] x % 2 = 1)).card; ∀ (I : Finset ℕ) (x H : ℕ → ℕ) (L : ℕ), I.Nonempty → (∀ i ∈ I, 0 < x i ∧ H i ≤ L ∧ S (x i) (3 * L)) → (∀ i ∈ I, ∀ j ∈ I, ∃ a b : ℕ, a ≤ H i ∧ b ≤ H j ∧ T^[a] (x i) = T^[b] (x j)) → ∃ e ∈ I, ∃ t : ℕ → ℕ, t e = H e ∧ (∀ i ∈ I, t i ≤ H i ∧ T^[t i] (x i) = T^[H e] (x e)) ∧ (∀ i ∈ I, ∀ j ∈ I, ∀ a b : ℕ, a ≤ H i → b ≤ H j → T^[a] (x i) = T^[b] (x j) → t i + b = t j + a ∧ W (x i) (t i) + W (x j) b = W (x j) (t j) + W (x i) a))) := by
  classical
  intro T S W I x H L hI hS meet
  obtain ⟨o, ho⟩ := hI
  have aux (i : ℕ) : ∃ d, i ∈ I → d ≤ 2*L ∧ T^[d] (x i) = T^[L] (x o) := by
    by_cases hi : i ∈ I
    · obtain ⟨a,b,ha,hb,h⟩ := meet i hi o ho
      have h1 := (hS i hi).2.1
      have h2 := (hS o ho).2.1
      refine ⟨L - b + a, fun _ => ⟨by omega, ?_⟩⟩
      rw [Function.iterate_add_apply, h, ← Function.iterate_add_apply,
        Nat.sub_add_cancel (by omega)]
    · exact ⟨0, fun h => (hi h).elim⟩
  choose d hd using aux
  have sync (i) (hi : i ∈ I) (j) (hj : j ∈ I) (a b : ℕ)
      (ha : a ≤ H i) (hb : b ≤ H j) (he : T^[a] (x i) = T^[b] (x j)) :
      d i + b = d j + a := by
    have heq : T^[d i + b] (x j) = T^[d j + a] (x j) := by
      rw [Function.iterate_add_apply, ← he, ← Function.iterate_add_apply, add_comm (d i), add_comm (d j),
        Function.iterate_add_apply, Function.iterate_add_apply,
        (hd i hi).2, (hd j hj).2]
    have h1 := (hd i hi).1
    have h2 := (hd j hj).1
    have h3 := (hS i hi).2.1
    have h4 := (hS j hj).2.1
    have hs := (hS j hj).2.2
    rcases lt_trichotomy (d i+b) (d j+a) with h|h|h
    · exact (hs _ _ h (by omega) heq).elim
    · exact h
    · exact (hs _ _ h (by omega) heq.symm).elim
  obtain ⟨e, he, hmin⟩ := Finset.exists_min_image I (fun i => H i + 2*L - d i) ⟨o, ho⟩
  let t := fun i => d i + H e - d e
  have spec (i) (hi : i ∈ I) :
      t i ≤ H i ∧ t i + d e = d i + H e ∧ T^[t i] (x i) = T^[H e] (x e) := by
    obtain ⟨a,b,ha,hb,hab⟩ := meet i hi e he
    have h := sync i hi e he a b ha hb hab
    have hm := hmin i hi
    have h1 := (hd i hi).1
    have h2 := (hd e he).1
    unfold t
    refine ⟨by omega, by omega, ?_⟩
    rw [show d i + H e - d e = H e - b + a by omega,
      Function.iterate_add_apply, hab, ← Function.iterate_add_apply, Nat.sub_add_cancel hb]
  have addW (z m n : ℕ) : W z (m+n) = W z m + W (T^[m] z) n := by
    have count (u k : ℕ) : W u k = ∑ i ∈ Finset.range k,
        if T^[i] u % 2 = 1 then (1 : ℕ) else 0 := by simp [W]
    rw [count, count, count, Finset.sum_range_add]
    simp only [add_comm m, Function.iterate_add_apply]
  refine ⟨e,he,t,by unfold t; omega,fun i hi => ⟨(spec i hi).1, (spec i hi).2.2⟩, ?_⟩
  intro i hi j hj a b ha hb hab
  have h := sync i hi j hj a b ha hb hab
  have h1 := (spec i hi).2.1
  have h2 := (spec j hj).2.1
  have h3 := (spec i hi).2.2.trans (spec j hj).2.2.symm
  refine ⟨by omega, ?_⟩
  by_cases hle : a ≤ t i
  · have hi' := addW (x i) a (t i - a)
    have hj' := addW (x j) b (t i - a)
    rw [show a + (t i - a) = t i by omega, hab] at hi'
    rw [show b + (t i - a) = t j by omega] at hj'
    omega
  · have hi' := addW (x i) (t i) (a - t i)
    have hj' := addW (x j) (t j) (a - t i)
    rw [show t i + (a - t i) = a by omega, h3] at hi'
    rw [show t j + (a - t i) = b by omega] at hj'
    omega
