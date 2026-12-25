import Mathlib
import Conjectures.Bsd.ClosureLowerSeedBridgeV1

open Filter Set
open Conjectures.Bsd.LowerSeedBridgeV1.Models

theorem Conjectures.Bsd.LowerLsGoodUltrafilter : (Conjectures.Bsd.LowerSeedBridgeV1.Models.LsGoodUltrafilter) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- 1. Existence of free ultrafilter on ℕ
    exact ⟨Ultrafilter.of (cofinite : Filter ℕ), Ultrafilter.of_le cofinite⟩
  · -- 2. Characterization via cofinite sets
    intro U
    constructor
    · intro hU s hs
      exact hU hs.compl_mem_cofinite
    · intro hU s hs
      have hfin : sᶜ.Finite := mem_cofinite.mp hs
      have := hU sᶜ hfin
      simpa using this
  · -- 3. Finite-intersection closure
    intro U s hs
    exact (Filter.biInter_finset_mem s).mpr hs
  · -- 4. Diagonalization of decreasing chain of infinite sets
    intro A hanti hinf
    let f : ℕ → ℕ := Nat.rec
      (hinf 0).nonempty.choose
      (fun n prev => ((hinf (n + 1)).exists_gt prev).choose)
    have hf_mem : ∀ n, f n ∈ A n := by
      intro n
      cases n with
      | zero => exact (hinf 0).nonempty.choose_spec
      | succ k => exact ((hinf (k + 1)).exists_gt (f k)).choose_spec.1
    have hf_lt : ∀ n, f n < f (n + 1) := fun n =>
      ((hinf (n + 1)).exists_gt (f n)).choose_spec.2
    have hf_mono : StrictMono f := strictMono_nat_of_lt_succ hf_lt
    have hA_mono : ∀ {m n}, m ≤ n → A n ⊆ A m := by
      intro m n hmn
      induction hmn with
      | refl => exact Subset.rfl
      | step _ ih => exact (hanti _).trans ih
    refine ⟨Set.range f, Set.infinite_range_of_injective hf_mono.injective, fun n => ?_⟩
    refine (Set.finite_lt_nat n |>.image f).subset fun x hx => ?_
    obtain ⟨⟨k, rfl⟩, hnot⟩ := hx
    refine ⟨k, ?_, rfl⟩
    exact lt_of_not_ge fun hk => hnot (hA_mono hk (hf_mem k))
