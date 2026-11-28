import Mathlib

/-!
Compactness of rows of a Boolean matrix: there is a limiting row `g` such that
for every finite initial segment `[0,k]` some row at or beyond `k` agrees with `g`
there.  Proved with the nonprincipal `hyperfilter` ultrafilter on ℕ.
-/

open Filter

theorem Conjectures.Cuts.Task026d42ecaec0788098b50eeb :
    ∀ (f : ℕ → ℕ → Bool), ∃ g : ℕ → Bool, ∀ k : ℕ, ∃ m ≥ k, ∀ i ≤ k, f m i = g i := by
  intro f
  classical
  let U : Ultrafilter ℕ := hyperfilter ℕ
  let g : ℕ → Bool := fun i => if ∀ᶠ m in (U : Filter ℕ), f m i = true then true else false
  refine ⟨g, ?_⟩
  have hg : ∀ i : ℕ, ∀ᶠ m in (U : Filter ℕ), f m i = g i := by
    intro i
    by_cases h : ∀ᶠ m in (U : Filter ℕ), f m i = true
    · simpa [g, h]
    · have hnot : ∀ᶠ m in (U : Filter ℕ), ¬ f m i = true :=
        (U.em (fun m => f m i = true)).resolve_left h
      have hfalse : ∀ᶠ m in (U : Filter ℕ), f m i = false := by
        filter_upwards [hnot] with m hm
        cases hfi : f m i <;> simp_all
      simpa [g, h] using hfalse
  have hEv : ∀ k : ℕ, ∀ᶠ m in (U : Filter ℕ), ∀ i ≤ k, f m i = g i := by
    intro k
    induction k with
    | zero =>
        simpa using hg 0
    | succ k ih =>
        filter_upwards [ih, hg (k + 1)] with m hm1 hm2 i hi
        by_cases hik : i ≤ k
        · exact hm1 i hik
        · have hieq : i = k + 1 := by omega
          simpa [hieq] using hm2
  intro k
  have hge : ∀ᶠ m in (U : Filter ℕ), k ≤ m :=
    (eventually_ge_atTop k).filter_mono Nat.hyperfilter_le_atTop
  have hboth : ∀ᶠ m in (U : Filter ℕ), (∀ i ≤ k, f m i = g i) ∧ k ≤ m := by
    filter_upwards [hEv k, hge] with m hm hmge
    exact ⟨hm, hmge⟩
  rcases hboth.exists with ⟨m, hm, hmge⟩
  exact ⟨m, hmge, hm⟩
