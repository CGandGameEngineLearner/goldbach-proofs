import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Ring.Int.Defs
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.Ring

/- LUOLINGc325, EDGE-Public 9eae387a, volume IV, C3 (line 143).
   A nonconstant affine form has at most one exceptional integer. -/
private theorem avoid_one (a b : ℤ) (ha : a ≠ 0) :
    ∃ m : ℕ, ∀ n : ℕ, m ≤ n → (n:ℤ)*a+b ≠ 0 := by
  by_cases he : ∃ t : ℕ, (t:ℤ)*a+b = 0
  · obtain ⟨t,ht⟩ := he
    refine ⟨t+1, fun n hn h => ?_⟩
    have hn' : (t:ℤ) < n := Int.ofNat_lt.mpr hn
    apply mul_ne_zero (sub_ne_zero.mpr hn'.ne') ha
    rw [sub_mul, sub_eq_zero]
    exact add_right_cancel (h.trans ht.symm)
  · exact ⟨0, fun n _ h => he ⟨n,h⟩⟩

theorem Conjectures.GeneralizedRamanujan.LegAffineSeparation : (by
  classical
  exact ∀ (V : Type) [AddCommGroup V] (I : Type) [Fintype I] (a b : I → V →+ ℤ) (d e : ℕ) (u w v z : V), (∀ i, (d:ℤ)*a i u+e*b i w ≠ 0) → ∃ N : ℕ, ∀ n ≥ N, ∀ i, (d:ℤ)*a i (n • u+v)+e*b i (n • w+z) ≠ 0) := by
  classical
  intro V _ I _ a b d e u w v z h
  have ht := fun i => avoid_one _ ((d:ℤ)*a i v+e*b i z) (h i)
  choose m hm using ht
  refine ⟨Finset.univ.sup m, fun n hn i => ?_⟩
  have hh := hm i n (le_trans (Finset.le_sup (f := m) (Finset.mem_univ i)) hn)
  rw [map_add, map_add, map_nsmul, map_nsmul, nsmul_eq_mul, nsmul_eq_mul]
  convert hh using 1
  ring
