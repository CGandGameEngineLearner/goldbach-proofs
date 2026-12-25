import Conjectures.Collatz.BasinUnitDensity.Density34
import Conjectures.Collatz.BasinOddClock

/- For odd targets we transfer Lech Mazur's positive lower density
theorem for ordinary Collatz predecessors to the shortcut map.
The 34 supporting modules are a port of his Apache-2.0 formalization.
Density01 contains the original notices, license and archive identifiers.
https://www.proofatlas.ai/sources/positive-lower-density-collatz-predecessors/
The clock change is the verified community result BasinOddClock. -/

open Finset
open Erdos1135.ND.PositiveDensity

theorem Conjectures.Collatz.BasinUnitDensity : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let R : ℕ → ℕ → Prop := fun x t => ∃ k : ℕ, Tn k x = t; let cnt : ℕ → (ℕ → Prop) → ℕ := fun n p => (@Finset.filter ℕ p (fun i => Classical.propDecidable (p i)) (Finset.range n)).card; let F : ℕ → ℕ → ℝ := fun t X => (cnt X (fun i => R (i + 1) t) : ℝ); ∀ t : ℕ, 0 < t → t % 2 = 1 → t % 3 ≠ 0 → ∃ c : ℝ, 0 < c ∧ ∃ A : ℕ, ∀ X : ℕ, A ≤ X → c * X ≤ F t X)) := by
  classical
  intro T U R cnt F t ht oddT unitT
  obtain ⟨c,hc,A,hA⟩ := generalTarget_predecessors_positive_lower_density ht
    (fun h => unitT (Nat.mod_eq_zero_of_dvd h))
  refine ⟨c,hc,A,fun X hX => (hA X hX).trans ?_⟩
  let C (x : ℕ) := if x % 2 = 0 then x / 2 else 3*x + 1
  let W (j x : ℕ) := Nat.rec (motive := fun _ => ℕ) x (fun _ y => C y) j
  have step (x : ℕ) : C x = Erdos1135.collatzStep x := by
    simp only [C, Erdos1135.collatzStep, CollatzConjecture.collatzStep, Nat.even_iff]
  have iter (j x : ℕ) : W j x = Erdos1135.collatzStep^[j] x := by
    induction j with
    | zero => rfl
    | succ j ih =>
      change C (W j x) = _
      rw [step,ih,Function.iterate_succ_apply']
  have move (x : ℕ) (h : Erdos1135.Reaches x t) : R x t := by
    obtain ⟨j,hj⟩ := h
    have e : W j x = t := (iter j x).trans hj
    have hit : ∃ k : ℕ, k ≤ j ∧ U k x = t :=
      Conjectures.Collatz.BasinOddClock x t j oddT e
    obtain ⟨k,_,hk⟩ := hit
    exact ⟨k,hk⟩
  change (Erdos1135.Terras.natCount (ordinaryPredecessorSet t) X : ℝ) ≤
    (cnt X (fun i => R (i + 1) t) : ℝ)
  apply Nat.cast_le.mpr
  unfold Erdos1135.Terras.natCount cnt
  rw [Nat.count_eq_card_filter_range]
  apply card_le_card_of_injOn (fun x => x-1)
  · intro x hx
    simp only [Finset.mem_coe,mem_filter,mem_range] at hx ⊢
    obtain ⟨hxX,hxt⟩ := hx
    obtain ⟨hp,hr⟩ := (show 0 < x ∧ Erdos1135.Reaches x t from hxt)
    rw [Nat.sub_add_cancel hp]
    exact ⟨by omega, move x hr⟩
  · intro x hx y hy eq
    have hx' : 0 < x ∧ Erdos1135.Reaches x t := (Finset.mem_filter.mp hx).2
    have hy' : 0 < y ∧ Erdos1135.Reaches y t := (Finset.mem_filter.mp hy).2
    change x-1 = y-1 at eq
    exact (Nat.sub_add_cancel hx'.1).symm.trans
      ((congrArg (fun k : ℕ => k + 1) eq).trans (Nat.sub_add_cancel hy'.1))
